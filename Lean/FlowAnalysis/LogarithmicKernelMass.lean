module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GreenLogarithm

@[expose] public section

/-!
# Actual integrability and exact mass of the planar logarithmic kernel

The plane retains its product maximum norm, while the radius in the
kernel is explicitly the Euclidean coordinate square radius.  The
Jacobian change-of-variables theorem proves integrability, and genuine
polar integration computes the mass.  The radial integral is obtained
from the actual derivative of -(1+r^2)^{-1}, its nonnegativity on the
positive half-line, and its limit at infinity.
-/

noncomputable section

namespace FlowAnalysis.LogarithmicKernelMass

open Set Filter MeasureTheory GreenLogarithm
open scoped Topology

abbrev Plane := ℝ × ℝ

def baseKernel (p : Plane) : ℝ := 2 / (1 + squareRadius p) ^ 2

def radialKernel (r : ℝ) : ℝ := 2 * r / (1 + r ^ 2) ^ 2

def radialPrimitive (r : ℝ) : ℝ := -(1 + r ^ 2)⁻¹

theorem baseKernel_nonneg (p : Plane) : 0 ≤ baseKernel p := by
  unfold baseKernel
  positivity

theorem baseKernel_continuous : Continuous baseKernel := by
  unfold baseKernel squareRadius
  fun_prop (disch := intro p; positivity)

theorem radialPrimitive_hasDerivAt (r : ℝ) :
    HasDerivAt radialPrimitive (radialKernel r) r := by
  have hq : 1 + r ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have h := ((((hasDerivAt_id r).pow 2).const_add 1).inv hq).neg
  unfold radialPrimitive radialKernel
  simpa [Pi.pow_def, Pi.inv_def, Pi.neg_def, neg_div] using h

theorem radialPrimitive_tendsto : Tendsto radialPrimitive atTop (𝓝 0) := by
  have hq : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  unfold radialPrimitive
  simpa only [Function.comp_def, neg_zero] using (tendsto_inv_atTop_zero.comp hq).neg

theorem radialKernel_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radialKernel r := by
  unfold radialKernel
  positivity

theorem radialKernel_integrable : IntegrableOn radialKernel (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r _ => radialPrimitive_hasDerivAt r)
    (fun _ hr => radialKernel_nonneg hr.le) radialPrimitive_tendsto

theorem radialKernel_integral : (∫ r in Ioi (0 : ℝ), radialKernel r) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r (_ : r ∈ Ici (0 : ℝ)) => radialPrimitive_hasDerivAt r)
    (fun r (hr : r ∈ Ioi (0 : ℝ)) => radialKernel_nonneg hr.le) radialPrimitive_tendsto
  simpa [radialPrimitive] using h

theorem squareRadius_polar (p : Plane) : squareRadius (polarCoord.symm p) = p.1 ^ 2 := by
  change (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2
  calc
    _ = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

theorem baseKernel_polar (p : Plane) :
    baseKernel (polarCoord.symm p) = 2 / (1 + p.1 ^ 2) ^ 2 := by
  rw [baseKernel, squareRadius_polar]

theorem polar_radial_integrable :
    IntegrableOn (fun p : Plane => radialKernel p.1) polarCoord.target := by
  have hθ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
    integrableOn_const (by simp)
  change Integrable (fun p : Plane => radialKernel p.1)
    ((volume : Measure Plane).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa only [mul_one] using radialKernel_integrable.mul_prod hθ

/-- Integrability is proved by the genuine polar Jacobian equivalence;
it is not inferred from the totalized value of a possibly undefined integral. -/
theorem baseKernel_integrable : Integrable baseKernel := by
  rw [← integrableOn_univ]
  apply (integrableOn_congr_set_ae polarCoord_source_ae_eq_univ).mp
  rw [← polarCoord.symm_image_target_eq_source]
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn baseKernel).mpr
  apply polar_radial_integrable.congr_fun _ polarCoord.open_target.measurableSet
  intro p hp
  dsimp only
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1, smul_eq_mul, baseKernel_polar]
  unfold radialKernel
  ring

/-- The exact two-dimensional mass, with Lebesgue normalization 2*pi. -/
theorem baseKernel_integral : (∫ p : Plane, baseKernel p) = 2 * Real.pi := by
  rw [← integral_comp_polarCoord_symm baseKernel]
  have he : (fun p : Plane => p.1 • baseKernel (polarCoord.symm p)) =
      fun p => radialKernel p.1 * 1 := by
    funext p
    rw [smul_eq_mul, baseKernel_polar]
    unfold radialKernel
    ring
  rw [he, polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul radialKernel (fun _ : ℝ => (1 : ℝ)), radialKernel_integral]
  simp [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  ring

end FlowAnalysis.LogarithmicKernelMass
