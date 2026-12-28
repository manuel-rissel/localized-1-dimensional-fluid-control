module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GreenLerayProjection
public import FlowAnalysis.GreenKernelDetection

@[expose] public section

/-!
# Convolution algebra for the actual Green projection

The convolution of a locally integrable kernel with the divergence of a
compact smooth vector field is the sum of derivatives of its scalar
component convolutions.  Differentiating once more gives the exact two
second derivatives needed for the off-support Hessian representation.
This keeps every derivative on a genuine smooth convolution until the
local kernel-differentiation theorem can be applied.
-/

noncomputable section

namespace FlowAnalysis.GreenConvolutionAlgebra

open Set MeasureTheory
open PhysicalStress PeriodicStationarity LocalCoreTransport ScalarConvolution
open GreenLerayProjection PeriodicGreenFunction GreenPotentialAnalytic

abbrev Plane := ℝ × ℝ

theorem convolve_divergence {K : Plane → ℝ} (hK : LocallyIntegrable K)
    (h : Plane → Plane) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) :
    convolve K (divergence h) = fun p =>
      fderiv ℝ (convolve K (fun y => (h y).1)) p (1, 0) +
      fderiv ℝ (convolve K (fun y => (h y).2)) p (0, 1) := by
  funext p
  rw [fderiv_convolve hK hh.fst (compactSupport_first hc),
    fderiv_convolve hK hh.snd (compactSupport_second hc)]
  have hI₁ := convolve_integrable hK
    (ScalarConvolution.directional_contDiff hh.fst (1, 0)).continuous
    ((compactSupport_first hc).fderiv_apply ℝ (1, 0)) p
  have hI₂ := convolve_integrable hK
    (ScalarConvolution.directional_contDiff hh.snd (0, 1)).continuous
    ((compactSupport_second hc).fderiv_apply ℝ (0, 1)) p
  simp only [convolve, divergence, directional, mul_add]
  exact integral_add hI₁ hI₂

theorem fderiv_convolve_divergence {K : Plane → ℝ} (hK : LocallyIntegrable K)
    (h : Plane → Plane) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h)
    (x e : Plane) :
    fderiv ℝ (convolve K (divergence h)) x e =
      fderiv ℝ (fun p => fderiv ℝ (convolve K (fun y => (h y).1)) p (1, 0)) x e +
      fderiv ℝ (fun p => fderiv ℝ (convolve K (fun y => (h y).2)) p (0, 1)) x e := by
  rw [convolve_divergence hK h hh hc]
  have h₁ := ScalarConvolution.directional_contDiff
    (convolve_contDiff hK hh.fst (compactSupport_first hc)) (1, 0)
  have h₂ := ScalarConvolution.directional_contDiff
    (convolve_contDiff hK hh.snd (compactSupport_second hc)) (0, 1)
  rw [fderiv_fun_add (h₁.differentiable (by simp) x) (h₂.differentiable (by simp) x),
    add_apply]

theorem dot_planarGradient (f : Plane → ℝ) (x e : Plane) :
    GreenLogarithm.dot e (planarGradient f x) = fderiv ℝ f x e := by
  have h := PhysicalStress.clm_apply_coordinates (fderiv ℝ f x) e
  simpa only [planarGradient, GreenLogarithm.dot, smul_eq_mul] using h.symm

theorem fderiv_projectionPotential (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) (x e : Plane) :
    fderiv ℝ (projectionPotential h) x e = -(2 * Real.pi)⁻¹ *
      (fderiv ℝ (fun p => fderiv ℝ
        (convolve PeriodicLogarithmicPotential.potential (fun y => (h y).1)) p (1, 0)) x e +
      fderiv ℝ (fun p => fderiv ℝ
        (convolve PeriodicLogarithmicPotential.potential (fun y => (h y).2)) p (0, 1)) x e) := by
  have hd := (potential_convolution_contDiff (divergence h)
    (GlobalVectorCalculus.divergence_contDiff hh)
    (divergence_hasCompactSupport hc)).differentiable (by simp) x
  unfold projectionPotential
  rw [fderiv_const_mul hd, smul_apply, smul_eq_mul,
    fderiv_convolve_divergence potential_locallyIntegrable h hh hc]

theorem dot_hessianColumn_coordinates {K : Plane → ℝ} {p : Plane}
    (hK : ContDiffAt ℝ 2 K p) (e d : Plane) :
    GreenLogarithm.dot e (hessianColumn K p d) =
      d.1 * fderiv ℝ (fun q => fderiv ℝ K q (1, 0)) p e +
      d.2 * fderiv ℝ (fun q => fderiv ℝ K q (0, 1)) p e := by
  have hd : DifferentiableAt ℝ (fderiv ℝ K) p :=
    (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [GreenKernelDetection.dot_hessianColumn hK]
  have h := PhysicalStress.clm_apply_coordinates (fderiv ℝ (fderiv ℝ K) p e) d
  simpa only [fderiv_clm_apply hd (differentiableAt_const ((1, 0) : Plane)),
    fderiv_clm_apply hd (differentiableAt_const ((0, 1) : Plane)),
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_const_apply,
    zero_apply, map_zero, zero_add, smul_eq_mul] using h

end FlowAnalysis.GreenConvolutionAlgebra
