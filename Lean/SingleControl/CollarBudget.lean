module

public import SingleControl.CollarExecution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Choosing admissible probe strengths before the packet scales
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

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : Signed.OutsideData m q e a r₀}

theorem travel_retreat (dom : Domain Ω Γ) (p : Densities c) (hb : ∀ k, 0 < b₀ k) :
    travel dom p (retreat b₀) = ∑ k : ↥F, b₀ k * (Signed.motion dom p k.val).bounded.choose := by
  simp only [travel,retreat,List.map_map,List.map_reverse,List.sum_reverse,Function.comp_def,
    abs_of_pos (hb _),Finset.sum_map_toList]

def Affordable (dom : Domain Ω Γ) (B : Inlet.Band p t) (K : Set ℝ)
    (b₀ : ↥F → ℝ) (g r₀ : ℝ) :=
  travel dom p (retreat b₀) ≤ 1 ∧ travel dom p (retreat b₀) ≤ r₀ ∧
  ∀ T > 0, SmallProbes dom B K (retreat b₀) (T*g/4) T

theorem finite_budget {P : Type} [Fintype P] {A : P → ℝ}
    (hA : ∀ k, 0 < A k) (hC : 0 < C) :
    ∃ D : P → ℝ, (∀ k, 0 < D k) ∧
      ∀ b : P → ℝ, (∀ k, b k < D k) → ∑ k, b k*A k ≤ C := by
  let n := (Fintype.card P:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have ht : 0 < C/(n+1) := by positivity
  refine ⟨fun k => C/(n+1)/A k,fun k => div_pos ht (hA k),?_⟩
  intro b hb
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => ((lt_div_iff₀ (hA k)).mp (hb k)).le)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ht.le).trans_eq (mul_div_cancel₀ _ (by positivity : n+1 ≠ 0)))

theorem Window.probe_budget (q : Window B U u) (e : Persistent dom B F U)
    (hg : 0 < g) (hr : 0 < r₀) :
    ∃ D : ↥F → ℝ, (∀ k, 0 < D k) ∧ ∀ b : ↥F → ℝ, (∀ k, 0 < b k) →
      (∀ k, b k < D k) → Affordable dom B q.levels b g r₀ := by
  let := Classical.choice (finite_branches B)
  let S (k : ↥F) := ⋃ i, (inputs dom B F k i) '' Icc q.left q.right
  have hs (k : ↥F) : IsCompact (S k) := isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn
      ((B.probe_continuous i (Separate.V_continuous dom p k.val).continuousOn).mono
        (q.inside.trans e.inside))
  choose N hN using fun k => (hs k).exists_bound_of_continuousOn (f := id) continuousOn_id
  let A (k : ↥F) := |N k| + |(Signed.motion dom p k.val).bounded.choose| + 1
  have hA (k) : 0 < A k := by unfold A; positivity
  obtain ⟨D,hD,hd⟩ := finite_budget hA (lt_min zero_lt_one (lt_min hr
    (by positivity : 0 < g/256)))
  refine ⟨D,hD,?_⟩
  intro b hb hb'
  have h := hd b hb'
  have ht : travel dom p (retreat b) ≤ ∑ k, b k*A k := by
    rw [travel_retreat dom p hb]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (by unfold A; linarith [abs_nonneg (N k)])) (hb k).le
  rw [le_min_iff,le_min_iff] at h
  refine ⟨ht.trans h.1,ht.trans h.2.1,?_⟩
  intro T hT i v hv z hz
  have hv' (k : ↥F) : ‖inputs dom B F k i v‖ ≤ A k := by
    have hm : inputs dom B F k i v ∈ S k := mem_iUnion.mpr ⟨i,v,Ioo_subset_Icc_self hv,rfl⟩
    exact (hN k _ hm).trans ((le_abs_self _).trans
      (by unfold A; linarith [abs_nonneg (Signed.motion dom p k.val).bounded.choose]))
  have he := (Finset.sum_le_sum (s := Finset.univ)
    fun k _ => mul_le_mul_of_nonneg_left (hv' k) (hb k).le).trans_lt
      (h.2.2.trans_lt (by linarith : g/256 < g/128))
  rw [vectors_retreat] at hz
  have hh := PacketCut.probe_bound (fun k => (hb k).le) he (Or.inr hz)
  linarith [mul_lt_mul_of_pos_left hh hT]

end SingleControl.CollarWave
