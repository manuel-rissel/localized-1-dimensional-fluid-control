module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Zero total integral for compactly supported solenoidal planar fields

Compact support gives integrability, and integration by parts gives the
zero integral on the plane. A torus application also requires a chart
that preserves the integral.
-/

open MeasureTheory

namespace FlowAnalysis.CompactMomentum

abbrev Plane := ℝ × ℝ

/-- A genuine directional derivative of a compactly supported `C¹` function
is integrable with respect to ordinary planar Lebesgue measure. -/
theorem directional_derivative_integrable (f : Plane → ℝ)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (e : Plane) :
    Integrable (fun z => fderiv ℝ f z e) := by
  have hcont : Continuous (fun z => fderiv ℝ f z e) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact hcont.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e)

/-- The integral of a directional derivative vanishes. This is proved by
integration by parts with the constant test function one; compact support
justifies all three integrability conditions. -/
theorem directional_derivative_integral_zero (f : Plane → ℝ)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (e : Plane) :
    (∫ z, fderiv ℝ f z e) = 0 := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Plane)) (f := fun _ => (1 : ℝ)) (g := f) (v := e)
    (by simp)
    (by simpa only [one_mul] using directional_derivative_integrable f hf hc e)
    (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const (c := (1 : ℝ))) (fun x _ => hdiff x)
  simpa using h

/-- A compactly supported divergence integrates to zero. -/
theorem divergence_integral_zero (f g : Plane → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (∫ z, fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1)) = 0 := by
  rw [integral_add (directional_derivative_integrable f hf hfc (1, 0))
    (directional_derivative_integrable g hg hgc (0, 1)),
    directional_derivative_integral_zero f hf hfc (1, 0),
    directional_derivative_integral_zero g hg hgc (0, 1), add_zero]

/-- Product-rule calculation for the coordinate-weighted flux. -/
theorem coordinate_flux_divergence (f g : Plane → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : Plane) :
    fderiv ℝ (fun p : Plane => p.1 * f p) z (1, 0) +
      fderiv ℝ (fun p : Plane => p.1 * g p) z (0, 1) =
      f z + z.1 * (fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1)) := by
  change (fderiv ℝ (Prod.fst * f) z) (1, 0) +
    (fderiv ℝ (Prod.fst * g) z) (0, 1) = _
  rw [fderiv_mul differentiableAt_fst (hf z), fderiv_mul differentiableAt_fst (hg z)]
  simp only [add_apply, smul_apply,
    fderiv_fst, ContinuousLinearMap.coe_fst', smul_eq_mul]
  ring

/-- The corresponding calculation for the second coordinate. -/
theorem second_coordinate_flux_divergence (f g : Plane → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : Plane) :
    fderiv ℝ (fun p : Plane => p.2 * f p) z (1, 0) +
      fderiv ℝ (fun p : Plane => p.2 * g p) z (0, 1) =
      g z + z.2 * (fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1)) := by
  change (fderiv ℝ (Prod.snd * f) z) (1, 0) +
    (fderiv ℝ (Prod.snd * g) z) (0, 1) = _
  rw [fderiv_mul differentiableAt_snd (hf z), fderiv_mul differentiableAt_snd (hg z)]
  simp only [add_apply, smul_apply,
    fderiv_snd, ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Both components of a compactly supported divergence-free `C¹` planar
field have zero total integral. No stream function or mean-zero premise is
assumed. The proof integrates `div(x_i F)=F_i+x_i div F`. -/
theorem solenoidal_integrals_zero (f g : Plane → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hdiv : ∀ z, fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1) = 0) :
    (∫ z, f z) = 0 ∧ (∫ z, g z) = 0 := by
  have hfd := hf.differentiable (by norm_num)
  have hgd := hg.differentiable (by norm_num)
  constructor
  · have h := divergence_integral_zero (fun p : Plane => p.1 * f p)
      (fun p : Plane => p.1 * g p) (contDiff_fst.mul hf) (contDiff_fst.mul hg)
      hfc.mul_left hgc.mul_left
    simp only [coordinate_flux_divergence f g hfd hgd, hdiv, mul_zero, add_zero] at h
    exact h
  · have h := divergence_integral_zero (fun p : Plane => p.2 * f p)
      (fun p : Plane => p.2 * g p) (contDiff_snd.mul hf) (contDiff_snd.mul hg)
      hfc.mul_left hgc.mul_left
    simp only [second_coordinate_flux_divergence f g hfd hgd, hdiv, mul_zero, add_zero] at h
    exact h

end FlowAnalysis.CompactMomentum
