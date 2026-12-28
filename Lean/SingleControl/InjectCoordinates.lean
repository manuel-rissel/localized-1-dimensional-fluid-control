module
public import SingleControl.InjectBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coordinates for a finite-dimensional space of continuous vorticities -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter SingleControl.Ages LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "μ" => volume.restrict Ω

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {w h : Fin (n+1) → Plane → ℝ} {q : Fin (n+1) → Scalar Ω} {v : Fin (n+1) → ℝ}


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {L : E →ₗ[ℝ] Scalar Ω} {η ζ : ℝ}


/-- The target is an actual L² class. Its representative only has to be
continuous on the closure of the domain. -/
def Regular (L : E →ₗ[ℝ] Scalar Ω) : Prop :=
  ∀ y, ∃ u : Plane → ℝ, ContinuousOn u (closure Ω) ∧ ⇑(L y) =ᵐ[μ] u

theorem coordinates (dom : Domain Ω Γ) (hL : Regular L) (e : Module.Basis (Fin n) ℝ E) :
    ∃ w : Fin (n+1) → Plane → ℝ, Centered μ (volume.real Ω) w ∧
      (∃ M : ℝ, 0 ≤ M ∧ Tests w M) ∧
      ∃ c : E →ₗ[ℝ] (Fin (n+1) → ℝ), ∀ y, ⇑(L y) =ᵐ[μ] combine w (c y) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  choose u hu hu' using fun i => hL (e i)
  obtain ⟨g,⟨M,hM⟩,hg⟩ := bounded_rows dom hu
  obtain ⟨w,hw⟩ := constant_row dom n
  let c := (augment Ω (volume.real Ω) g).comp e.equivFun.toLinearMap
  refine ⟨_,zero_mean hw hM 1,⟨_,zero_le_one.trans (le_max_left _ _),
    tests_centered hw hM zero_lt_one⟩,c,?_⟩
  intro y
  let v := e.equivFun y
  have hsum : L y = ∑ i, v i • L (e i) := by
    have ht := congrArg L (e.sum_repr y)
    simpa only [v,e.equivFun_apply,map_sum,map_smul] using ht.symm
  have hae (i) : ⇑(v i • L (e i)) =ᵐ[μ] fun x => v i * g i.succ x := by
    filter_upwards [Lp.coeFn_smul (v i) (L (e i)),hu' i,hg i] with x h₁ h₂ h₃
    rw [h₁,Pi.smul_apply,h₂,h₃,smul_eq_mul]
  rw [hsum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => v i • L (e i)),
    ae_all_iff.mpr hae] with x hx hx'
  rw [hx,Finset.sum_apply]
  exact (Finset.sum_congr rfl fun i _ => hx' i).trans (augment_combine
    (Ω := Ω) (A := volume.real Ω) g v x).symm

end SingleControl.Injection
