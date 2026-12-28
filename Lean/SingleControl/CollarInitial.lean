module

public import SingleControl.CollarOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The backward test applied at a physical point that survives the outward cut
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

theorem OnBranch.site (B : Inlet.Band p t) (i : Inlet.Fibre p t) (h : ℝ)
    (hv : v ∈ U) (hd : d ∈ Ioc 0 (R/8)) :
    OnBranch B U i R h (site B i v d) {position B i h v d} :=
  ⟨v,hv,d,⟨hd.1,by linarith [hd.1,hd.2]⟩,rfl,rfl⟩

/-- A word with a backward test for every depth above κ. -/
def InverseTest (B : Inlet.Band p t) (K : Set ℝ) (κ ε : ℝ) (W : List (Leg U)) :=
  ∀ i, ∀ v ∈ K, ∀ z : Plane, κ ≤ z.2 →
    PacketCut.Robust (B.W i v,v) (PacketCut.inverse W) z (κ/8) ε (fun y => κ/8 < y.2)

theorem Realizes.backward {A : List (Action w f Ω)} {W : List (Leg U)}
    (hw : Realizes B K R h 0 M (κ/8) ε W A) (hb : InverseTest B K κ ε W)
    (hk : K ⊆ U) (hv : v ∈ K) (hd : d ∈ Ioc 0 (R/8))
    (hy : κ ≤ (position B i h v d).2) :
    ∃ y, Walk (-1) Ω A.reverse (site B i v d) y ∧ dist y (site B i v d) ≤ M*h ∧
      OnBranch B U i R h y {z | κ/8 < z.2 ∧ dist z (position B i h v d) ≤ 23} := by
  obtain ⟨y,hw',_⟩ := hw i v hv d hd _ (by simp) _ (OnBranch.site B i _ (hk hv) hd)
    true _ (hb _ _ hv _ hy)
  exact ⟨y,hw'.mono (fun _ h => h.1),hw'.ends.2.2⟩

namespace Window
variable (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
  (band : Band f Ω E δ R) (m : Cut.OutwardLift p Y)

include e a band in
theorem initial_depth (hk : K ⊆ q.levels) (hc : IsCompact K) (hY : ProfileLift p Y)
    (hr : 0 < r) (hT : 0 < T) (hκ : κ < r*T*q.m) :
    ∃ σ > 0, σ ≤ R/8 ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∀ v ∈ K, ∀ d ∈ Ioc 0 σ,
      site B i v d ∈ Cut.initial m.flow (closure Ω) (r*T*h) →
        κ ≤ (position B i h v d).2 := by
  have h₀ := q.sub.trans e.inside
  obtain ⟨_,_,σ,hσ,ht⟩ := cut_test a band isOpen_Ioo h₀ hc hk dom hY m
    hT hr (sub_pos.mpr hκ) 0
  refine ⟨min σ (R/8),lt_min hσ (by linarith [band.positive]),min_le_right _ _,?_⟩
  filter_upwards [ht] with h h₁
  intro i v hv d hd hx
  by_contra! hh
  have h₂ := h₁ i v hv d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩ _ (by simp) _
    (OnBranch.site B i _ (hk hv) ⟨hd.1,hd.2.trans (min_le_right _ _)⟩)
  have he : (B.Xtest i (Separate.Y dom p) v).2 ≤ -q.m := by
    change -v * |deriv p.u (B.a i v)| ≤ -q.m
    rw [neg_mul]
    exact neg_le_neg (q.flux i v (Ioo_subset_Icc_self (hk hv)))
  exact h₂.2.1 (PacketCut.outward hT hr he (by linarith)) hx

end Window
end SingleControl.CollarWave
