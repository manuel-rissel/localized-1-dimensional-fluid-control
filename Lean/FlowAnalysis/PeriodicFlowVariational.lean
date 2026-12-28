module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicForwardFlow
public import FlowAnalysis.FundamentalOperator
public import FlowAnalysis.LinearEvolutionParameter

@[expose] public section

/-!
# The actual variational fundamental family along periodic flows

The coefficient is the genuine derivative of the vector field evaluated on
the constructed trajectory. Its uniform bound is proved, and the existing
iterated-integral construction gives an invertible fundamental family.
This module also proves a uniform quadratic Taylor remainder for the field.
-/

noncomputable section

namespace FlowAnalysis.PeriodicFlowVariational

open Set Metric PeriodicForwardFlow
open scoped NNReal

abbrev Plane := ℝ × ℝ

theorem derivative_contDiff (Z : Field) :
    ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Z.value) :=
  Z.smooth.fderiv_right (by simp)

def derivativeLipschitzConstant (Z : Field) : ℝ≥0 :=
  Classical.choose (exists_global_lipschitz (fderiv ℝ Z.value)
    (derivative_contDiff Z) (fderiv_periodic Z.value Z.periodic))

theorem derivative_lipschitz (Z : Field) :
    LipschitzWith (derivativeLipschitzConstant Z) (fderiv ℝ Z.value) :=
  Classical.choose_spec (exists_global_lipschitz (fderiv ℝ Z.value)
    (derivative_contDiff Z) (fderiv_periodic Z.value Z.periodic))

theorem derivative_norm_le (Z : Field) (x : Plane) :
    ‖fderiv ℝ Z.value x‖ ≤ lipschitzConstant Z :=
  norm_fderiv_le_of_lipschitz ℝ (value_lipschitz Z)

theorem quadratic_remainder (Z : Field) (x y : Plane) :
    ‖Z.value y - Z.value x - fderiv ℝ Z.value x (y - x)‖ ≤
      (derivativeLipschitzConstant Z : ℝ) * ‖y - x‖ ^ 2 := by
  have hb : ∀ u ∈ closedBall x ‖y - x‖,
      ‖fderiv ℝ Z.value u - fderiv ℝ Z.value x‖ ≤
        (derivativeLipschitzConstant Z : ℝ) * ‖y - x‖ := by
    intro u hu
    apply ((derivative_lipschitz Z).norm_sub_le u x).trans
    gcongr
    exact (mem_closedBall_iff_norm.mp hu)
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun u _ => Z.smooth.differentiable (by simp) u) hb
    (mem_closedBall_self (norm_nonneg _))
    (show y ∈ closedBall x ‖y - x‖ by rw [mem_closedBall_iff_norm])
  simpa only [pow_two, mul_assoc] using h

def coefficient (Z : Field) (x : Plane) (t : ℝ) : Plane →L[ℝ] Plane :=
  -fderiv ℝ Z.value (flow Z t x)

theorem coefficient_continuous (Z : Field) (x : Plane) : Continuous (coefficient Z x) :=
  ((derivative_contDiff Z).continuous.comp
    ((flow_continuous Z).comp (continuous_id.prodMk continuous_const))).neg

theorem coefficient_joint_continuous (Z : Field) :
    Continuous (fun p : ℝ × Plane => coefficient Z p.2 p.1) :=
  ((derivative_contDiff Z).continuous.comp (flow_continuous Z)).neg

theorem coefficient_norm_le (Z : Field) (x : Plane) (t : ℝ) :
    ‖coefficient Z x t‖ ≤ lipschitzConstant Z := by
  simpa only [coefficient, norm_neg] using derivative_norm_le Z (flow Z t x)

/-- An invertible continuous linear map, obtained from the convergent
fundamental series. Its identification with the spatial flow derivative
requires a separate remainder argument. -/
def variational (Z : Field) (t : ℝ) (x : Plane) : Plane ≃L[ℝ] Plane :=
  FundamentalOperator.fundamental (coefficient Z x) (coefficient_continuous Z x)
    (lipschitzConstant Z) (lipschitzConstant Z).coe_nonneg
    (coefficient_norm_le Z x) t

theorem variational_zero (Z : Field) (x : Plane) :
    variational Z 0 x = ContinuousLinearEquiv.refl ℝ Plane :=
  FundamentalOperator.fundamental_initial _ _ _ _ _

theorem variational_hasDerivAt (Z : Field) (t : ℝ) (x : Plane) :
    HasDerivAt (fun s => (variational Z s x : Plane →L[ℝ] Plane))
      ((fderiv ℝ Z.value (flow Z t x)).comp (variational Z t x : Plane →L[ℝ] Plane)) t := by
  simpa only [variational, coefficient, neg_neg] using
    FundamentalOperator.fundamental_hasDerivAt (coefficient Z x)
      (coefficient_continuous Z x) (lipschitzConstant Z)
      (lipschitzConstant Z).coe_nonneg (coefficient_norm_le Z x) t

theorem variational_apply_hasDerivAt (Z : Field) (t : ℝ) (x h : Plane) :
    HasDerivAt (fun s => variational Z s x h)
      (fderiv ℝ Z.value (flow Z t x) (variational Z t x h)) t := by
  change HasDerivAt (fun s => (variational Z s x : Plane →L[ℝ] Plane) h)
    (fderiv ℝ Z.value (flow Z t x) ((variational Z t x : Plane →L[ℝ] Plane) h)) t
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.map_zero, add_zero] using
    (variational_hasDerivAt Z t x).clm_apply (hasDerivAt_const t h)

theorem variational_norm_le (Z : Field) (t : ℝ) (x : Plane) :
    ‖(variational Z t x : Plane →L[ℝ] Plane)‖ ≤
      Real.exp ((lipschitzConstant Z : ℝ) * |t|) :=
  FundamentalOperator.fundamental_norm_le _ _ _ _ _ t

theorem variational_joint_continuous (Z : Field) :
    Continuous (fun p : ℝ × Plane => (variational Z p.1 p.2 : Plane →L[ℝ] Plane)) := by
  apply LinearEvolutionParameter.solution_joint_continuous
    (fun p : ℝ × Plane => FundamentalOperator.leftCoefficient (coefficient Z p.2) p.1)
    _ (fun _ => ContinuousLinearMap.id ℝ Plane) continuous_const
  exact (ContinuousLinearMap.compL ℝ Plane Plane Plane).continuous.comp
    (coefficient_joint_continuous Z).neg

end FlowAnalysis.PeriodicFlowVariational

end
