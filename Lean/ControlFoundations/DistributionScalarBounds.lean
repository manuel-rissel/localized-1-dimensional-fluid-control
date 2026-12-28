module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionScalarGroup
public import ControlFoundations.DistributionCancel

/-!
# The scalar evolution equation and estimates for the signed group

The scalar tests are measured by their actual periodic Sobolev seminorms.
The estimate is uniform on compact time intervals. Conjugating the
velocity equation by curl and Biot–Savart proves the full scalar generator,
including the constant Fourier mode.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionScalarGroup

open FlowAnalysis PhysicalPhaseSpace RealSmoothSobolev TorusSobolev
open DistributionSigned AdjointScalar LinearizedVorticityOperator
open AdjointDual DerivativeEnergyNorm

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

private theorem constant_norm (m : ℕ) (q : scalars) :
    ‖realize m (encode (constant (mean q)))‖ ≤
      (1 + (4 * Real.pi) * 2) * ‖realize m (encode q)‖ := by
  have he : constant (mean q) = q - curl (velocity q) := by
    apply Subtype.ext
    funext x
    change mean q = (q : (ℝ × ℝ) → ℝ) x - (curl (velocity q) : (ℝ × ℝ) → ℝ) x
    rw [curl_velocity,sub_sub_cancel]
  rw [he,map_sub,map_sub,encode_curl,add_mul,one_mul,mul_assoc]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl
    ((RealCurl.smoothOperator_norm_le m (velocity q)).trans
      (mul_le_mul_of_nonneg_left (velocity_bound m q) (by positivity))))

theorem rate_smul (m : ℕ) (Y : SmoothField) (t : ℝ) :
    rate m (t • Y) = |t| * rate m Y := by
  unfold rate HigherEnergyEvolution.backgroundCoefficient
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  ring

variable (Y : SmoothField) (hY : Y ∈ solenoidalFields)

theorem U_bound (m : ℕ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ T → ∀ q : scalars,
      ‖realize m (encode (U Y hY t q))‖ ≤ C * ‖realize m (encode q)‖ := by
  let B := Real.exp (T * rate (m+1) Y) * comparisonConstant (m+1)
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (comparisonConstant_nonneg _)
  refine ⟨(4 * Real.pi) * (B * 2) + (1 + (4 * Real.pi) * 2),by positivity,?_⟩
  intro t ht q
  have hr := R_norm Y hY (velocity q) (velocity_div _) (m+1) t
  rw [rate_smul,mul_one] at hr
  have he : Real.exp (|t| * rate (m+1) Y) * comparisonConstant (m+1) ≤ B :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (rate_nonneg _ _)))
      (comparisonConstant_nonneg _)
  rw [U_apply,map_add,map_add,encode_curl,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (constant_norm m q))
  rw [mul_assoc,mul_assoc B]
  exact (RealCurl.smoothOperator_norm_le m _).trans
    (mul_le_mul_of_nonneg_left
      (hr.trans (mul_le_mul he (velocity_bound m q) (norm_nonneg _) hB)) (by positivity))

theorem U_hasDerivAt (q : scalars) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => realize m (encode (U Y hY s q)))
      (realize m (encode (curl (-mixed Y (velocity (U Y hY t q)))))) t := by
  let W := fun s => R Y hY s (velocity q)
  have hd : HasDerivAt (fun s => ofSmooth (m+1) (W s))
      (ofSmooth (m+1) (-mixed Y (W t))) t := by
    apply FlowSobolevGenerator.hasDerivAt_of_ambient
    change HasDerivAt (fun s => realize (m+1) (W s)) (realize (m+1) (-mixed Y (W t))) t
    rw [map_neg,realize_mixed]
    exact R_hasDerivAt _ _ _ (velocity_div _) _ _
  let D := (ambient m).comp (RealCurl.curl m)
  have h := D.hasFDerivAt.comp_hasDerivAt t hd
  simp only [D, Function.comp_def, ContinuousLinearMap.comp_apply,
    RealCurl.curl_ofSmooth, ambient_ofSmooth] at h
  rw [U_velocity]
  simp only [U_apply,map_add,encode_curl]
  exact h.add_const _

/-- The vorticity group solves the scalar linearized Euler equation
for all real times and every integer Sobolev order. -/
theorem scalar_generator (q : scalars) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => realize m (encode (U Y hY s q)))
      (realize m (encode (-(DistributionCancel.transport Y (U Y hY t q) +
        DistributionCancel.transport (velocity (U Y hY t q)) (curl Y))))) t := by
  rw [← DistributionCancel.generator Y hY]
  exact U_hasDerivAt Y hY q m t

end ControlFoundations.DistributionScalarGroup
