module
public import SingleControl.JumpEnergyLimit
public import SingleControl.EnergySharp

/-! # Sharp convection comparison with a spatial gradient bound -/
@[expose] public noncomputable section
namespace SingleControl.JumpEnergy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Linearised.Wall
open scoped InnerProductSpace Topology ContDiff
variable {Ω Γ : Set Plane} {K ν T t M : ℝ}
local notation "μ" => volume.restrict Ω

theorem columns (A : Vec →L[ℝ] Vec) (w : Vec) :
    (∑ i : Fin 2, ⟪A (vectorEquiv (axis i)), w i • w⟫_ℝ) = ⟪A w,w⟫_ℝ := by
  have hw : (∑ i : Fin 2, w i • vectorEquiv (axis i)) = w := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two,vectorEquiv_apply,axis,vector]
  simp_rw [real_inner_smul_right,← real_inner_smul_left,← A.map_smul]
  rw [← sum_inner,← map_sum,hw]

/-- The columns are weak derivatives, so the estimate does not depend on
the representative of the comparator's Jacobian. -/
theorem convection (l : VelocityInterpolation Ω K) (v w : X Ω)
    (A : Plane → Vec →L[ℝ] Vec)
    (hv : ∀ i : Fin 2, ∀ᵐ x ∂μ, v.val i.succ x = A x (vectorEquiv (axis i)))
    (hm : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) :
    convectionForm l w w v ≤ M * ‖val Ω w‖ ^ 2 := by
  have hi (i : Fin 2) := L2.integrable_inner (𝕜 := ℝ) (v.val i.succ) (l.row i w w)
  have hw := (Lp.memLp (val Ω w)).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  simp only [convectionForm,L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_neg,
    Lp.norm_sq_eq_integral_norm_sq,← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)).neg (hw.const_mul _)
  filter_upwards [hm,eventually_all.mpr hv,eventually_all.mpr (fun i => l.row_ae i w w)]
    with x hx he hr
  have hr' (i : Fin 2) : l.row i w w x = val Ω w x i • val Ω w x := hr i
  change -(∑ i : Fin 2, ⟪v.val i.succ x, l.row i w w x⟫_ℝ) ≤ M * ‖val Ω w x‖^2
  simp only [he,hr',columns]
  exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((A x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) (norm_nonneg _)))

end SingleControl.JumpEnergy

