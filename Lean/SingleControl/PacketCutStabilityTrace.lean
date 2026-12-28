module
public import SingleControl.PacketCutStabilityLeg
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Arbitrary position errors at each elementary restart

Both integral curves use the same signed duration and frozen parameters.
At a leg's end any point within δ of the restarted curve may be passed
to the next leg. Observations within δ of this curve are covered at
every intermediate time as well.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut

open WavePacket WavePacket.Word Set Filter
open scoped Topology

variable {U : Set ℝ} {C S : Set Pt} {b x y z : Pt} {W : List (Leg U)}
    {κ δ ε : ℝ} {P : Pt → Prop}

/-- Arguments after the list are nominal start, nominal end, and actual
start. The exact trajectory in each leg is unique by `leg_unique`. -/
def Sync (b : Pt) (C : Set Pt) (κ ε δ : ℝ) :
    List (Leg U) → Pt → Pt → Pt → Prop
  | [], z, y, x => z = y ∧ z ∈ C ∧ dist x y ≤ ε ∧ κ/2 < x.2
  | l :: L, z, y, x => ∃ u v : ℝ → Pt, u 0 = z ∧ v 0 = x ∧
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (l.velocity b (u t)) t ∧ u t ∈ C) ∧
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (l.velocity b (v t)) t ∧
        ∀ q, dist q (v t) ≤ δ → dist q (u t) ≤ ε ∧ κ/2 < q.2) ∧
      ∀ q, dist q (v 1) ≤ δ → Sync b C κ ε δ L (u 1) y q

/-- Existence of an entire perturbed execution, including a free error at
the last endpoint. The condition on partial positions can be tested
independently at any time of the leg. -/
def Restarts (b : Pt) (δ : ℝ) (S : Set Pt) (P : Pt → Prop) :
    List (Leg U) → Pt → Prop
  | [], x => x ∈ S ∧ P x
  | l :: L, x => ∃ v : ℝ → Pt, v 0 = x ∧
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (l.velocity b (v t)) t ∧
        ∀ q, dist q (v t) ≤ δ → q ∈ S) ∧
      ∀ q, dist q (v 1) ≤ δ → Restarts b δ S P L q

theorem Sync.restarts (h : Sync b C κ ε δ W z y x)
    (hs : ∀ p ∈ C, ∀ q, dist q p ≤ ε → q ∈ S)
    (he : ∀ q, dist q y ≤ ε → P q) : Restarts b δ S P W x := by
  induction W generalizing z x with
  | nil =>
    rw [Sync] at h
    obtain ⟨rfl,hz,hx,_⟩ := h
    exact ⟨hs _ hz x hx,he x hx⟩
  | cons l L ih =>
    rw [Sync] at h
    obtain ⟨u,v,_,hv,hu,hv',hq⟩ := h
    exact ⟨v,hv,fun t ht => ⟨(hv' t ht).1,fun q h' =>
      hs _ (hu t ht).2 q ((hv' t ht).2 q h').1⟩,fun q h' => ih (hq q h')⟩

theorem ordered_stability (W : List (Leg U)) (A : ℝ) (hk : 0 < κ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ ∈ Ioc (0:ℝ) η, ∀ b : Pt, ‖b‖ ≤ A →
      ∀ C : Set Pt, (∀ p ∈ C, κ < p.2) → ∀ z y : Pt, OrderedRoute b C W z y →
        ∀ x : Pt, dist x z ≤ η → Sync b C κ ε δ W z y x := by
  induction W with
  | nil =>
    refine ⟨min ε (κ/2),lt_min he (half_pos hk),?_⟩
    intro δ _ b _ C hc z y hr x hx
    cases hr with
    | nil hz =>
      rw [Sync]
      obtain ⟨h₁,h₂⟩ := le_min_iff.mp hx
      exact ⟨rfl,hz,h₁,by linarith [hc _ hz,(abs_le.mp (coords h₂).2).1]⟩
  | cons l L ih =>
    obtain ⟨η,hη,tail⟩ := ih
    obtain ⟨r,hr,head⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (restart_leg l A hk (lt_min he hη))
    refine ⟨min r η,lt_min hr hη,?_⟩
    intro δ hd b hb C hc z y hw x hx
    have hd' := le_min_iff.mp hd.2
    cases hw with
    | cons _ u hu hu' hu'' =>
      obtain ⟨v,hv,hv',hclose⟩ := head (show r ∈ Ioc (0:ℝ) r from ⟨hr,le_rfl⟩)
        b hb u hu (fun t ht => hc _ (hu' t ht)) x (le_min_iff.mp hx).1
      have hdist (t) (ht : t ∈ Icc (0:ℝ) 1) (q) (hq : dist q (v t) ≤ δ) :=
        hclose t ht q (hq.trans hd'.1)
      rw [Sync]
      refine ⟨u,v,rfl,hv,fun t ht => ⟨hu t ht,hu' t ht⟩,fun t ht =>
        ⟨hv' t ht,fun q hq => ⟨(le_min_iff.mp (hdist t ht q hq).1).1,
          (hdist t ht q hq).2⟩⟩,?_⟩
      intro q hq
      exact tail δ ⟨hd.1,hd'.2⟩ b hb C hc _ _ hu'' q
        (le_min_iff.mp (hdist 1 (right_mem_Icc.mpr zero_le_one) q hq).1).2

/-- The tolerance is chosen before the level, branch, start and endpoint.
There is no upper bound on depth and no angular fundamental domain. -/
theorem route_stability (W : List (Leg U)) (A : ℝ) (hk : 0 < κ) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ b : Pt, ‖b‖ ≤ A →
      ∀ C : Set Pt, (∀ p ∈ C, κ < p.2) → ∀ z y : Pt, Route b C W z y →
        ∀ x : Pt, dist x z ≤ δ → Sync b C κ ε δ W z y x := by
  obtain ⟨η,hη,h⟩ := ordered_stability W A hk he
  filter_upwards [Ioc_mem_nhdsGT hη] with δ hd
  intro b hb C hc z y hw x hx
  exact h δ hd b hb C hc z y (route_ordered hw) x (hx.trans hd.2)

/-- Transfer a whole-word safety test to individually restarted legs. -/
theorem robust_restarts (W : List (Leg U)) (A : ℝ) (hk : 0 < κ) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ b : Pt, ‖b‖ ≤ A →
      ∀ (z : Pt) (P : Pt → Prop), Robust b W z κ ε P →
        ∀ x : Pt, dist x z ≤ δ →
          Restarts b δ {q | κ < q.2 ∧ dist q z ≤ 23} P W x := by
  filter_upwards [route_stability W A hk he] with δ hd
  rintro b hb z P ⟨y,hy,hP⟩ x hx
  have hc : ∀ p ∈ Safe z κ ε 23, κ < p.2 :=
    fun p hp => (hp p (by simpa using he.le)).1
  exact (hd b hb _ hc z y hy x hx).restarts (fun _ hp => hp) hP

end SingleControl.PacketCut
