module
public import Boundary.ScalarProduct

/-!
# Square integrability in time of the transport flux

The uniform bounds on scalar and kinetic energy leave two factors in
the flux estimate. Both are square integrable in time.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Spatial
variable {Ω : Set Plane} {K : ℝ}

theorem scalar_four_memLp {μ : Measure ℝ} {z : ℝ → Scalar Ω}
    {G : ℝ → H Ω} {B : ℝ} (hz : AEStronglyMeasurable z μ) (hG : MemLp G 2 μ)
    (hg : ∀ᵐ t ∂μ, DirichletGraph (z t) (G t)) (hb : ∀ᵐ t ∂μ, ‖z t‖^2 ≤ B) :
    MemLp (fun t => (scalarFour (z t))^2) 2 μ := by
  have hm := (scalarFour_aestronglyMeasurable hz).pow 2
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine ((hG.integrable_norm_pow (by norm_num)).const_mul
    (ladyConstant ^ 2 * B)).mono' (hm.pow 2) ?_
  filter_upwards [hg,hb] with t ht hz'
  simp only [Pi.pow_apply, Function.comp_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul]
  exact ht.lady.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz' (sq_nonneg _)) (sq_nonneg _))

theorem advect_memLp (l : VelocityInterpolation Ω K) {μ : Measure ℝ}
    {u : ℝ → X Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω} {B C : ℝ}
    (hu : MemLp u 2 μ) (hz : AEStronglyMeasurable z μ) (hG : MemLp G 2 μ)
    (hg : ∀ᵐ t ∂μ, DirichletGraph (z t) (G t))
    (hb : ∀ᵐ t ∂μ, ‖z t‖^2 ≤ B) (hc : ∀ᵐ t ∂μ, ‖val Ω (u t)‖ ≤ C) :
    MemLp (fun t => advect (u t) (z t)) 2 μ := by
  have hm := advect_aestronglyMeasurable l hu.aestronglyMeasurable hz hg
  have hi := hu.norm.integrable_mul (scalar_four_memLp hz hG hg hb)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine (hi.const_mul (K * ‖curl Ω‖ * C)).mono' (hm.norm.pow 2) ?_
  filter_upwards [hg,hc] with t ht hv
  have hk := l.nonneg
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (advect_sq l _ ht).trans ?_
  rw [Pi.mul_apply, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by positivity)) (norm_nonneg _)) (sq_nonneg _)

end LocalizedBoundary
