module
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Inversion of the prescribed drift in flux coordinates

The heat gradient operator A is accretive with a lower bound on its output.
The transport operator K cancels when tested against that output. Testing
by y + c A y makes the full equation coercive on the flux space.
-/

@[expose] public noncomputable section
namespace SingleControl.DriftCompare
open InnerProductSpace
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {ν : ℝ} {A K : V →L[ℝ] V}

omit [CompleteSpace V] in
private theorem lower (hν : 0 < ν) (ha : ∀ u, ν * ‖A u‖^2 ≤ ⟪A u,u⟫_ℝ)
    (hk : ∀ u, ⟪A u,K (A u)⟫_ℝ = 0) (u : V) :
    (1/2 : ℝ) * ‖u‖ * ‖u‖ ≤ ⟪u + (‖K‖^2 / ν) • A u,u-K (A u)⟫_ℝ := by
  rw [inner_add_left,real_inner_smul_left,inner_sub_right,inner_sub_right,hk,sub_zero,
    real_inner_self_eq_norm_sq]
  have h : ⟪u,K (A u)⟫_ℝ ≤ ‖u‖ * (‖K‖ * ‖A u‖) :=
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _))
  have he : ‖K‖^2 * ‖A u‖^2 ≤ (‖K‖^2 / ν) * ⟪A u,u⟫_ℝ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hν,mul_assoc,mul_comm (‖A u‖^2)]
    exact mul_le_mul_of_nonneg_left (ha _) (sq_nonneg _)
  nlinarith only [h,he,sq_nonneg (‖u‖ - ‖K‖ * ‖A u‖),sq_nonneg (‖K‖ * ‖A u‖)]

theorem solve_transport (hν : 0 < ν) (ha : ∀ u, ν * ‖A u‖^2 ≤ ⟪A u,u⟫_ℝ)
    (hk : ∀ u, ⟪A u,K (A u)⟫_ℝ = 0) (b : V) :
    ∃ x : V, x - K (A x) = b := by
  let c := ‖K‖^2 / ν
  let L := ContinuousLinearMap.id ℝ V + c • A
  let R := ContinuousLinearMap.id ℝ V - K.comp A
  let P : V →L[ℝ] V →L[ℝ] ℝ := (ContinuousLinearMap.precomp ℝ L).comp (innerSLFlip ℝ)
  have hc : IsCoercive (P.comp R) := ⟨1/2,by norm_num,lower hν ha hk⟩
  let e := hc.continuousLinearEquivOfBilin
  let v := (toDual ℝ V).symm (P b)
  let x := e.symm v
  have he (y : V) : ⟪L y,R x⟫_ℝ = ⟪L y,b⟫_ℝ := by
    change (P.comp R) (e.symm v) y = P b y
    rw [← hc.continuousLinearEquivOfBilin_apply,show hc.continuousLinearEquivOfBilin = e from rfl,
      e.apply_symm_apply]
    exact toDual_symm_apply
  let y := R x - b
  have hz : ⟪L y,y⟫_ℝ = 0 := (inner_sub_right _ _ _).trans (sub_eq_zero.mpr (he y))
  change ⟪y + c • A y,y⟫_ℝ = 0 at hz
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hz
  have hh : 0 ≤ c * ⟪A y,y⟫_ℝ := mul_nonneg (by unfold c; positivity)
    ((mul_nonneg hν.le (sq_nonneg _)).trans (ha y))
  have hy : y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg y])
  exact ⟨x,sub_eq_zero.mp hy⟩

end SingleControl.DriftCompare
