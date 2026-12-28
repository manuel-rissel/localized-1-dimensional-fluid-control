module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GreenConvolutionAlgebra
public import FlowAnalysis.LocalConvolutionDerivatives
public import FlowAnalysis.SeparatedControlRegion

@[expose] public section

/-!
# The actual off-support Leray kernel representation

The Green Poisson construction has already been identified with the full
Sobolev Leray projection.  Here its genuine physical point value is
identified with the Hessian integral whenever the translated compact
source support avoids the lattice poles.  The source's divergence is
handled by derivatives of its component convolutions, and the local
kernel differentiation theorem moves those derivatives onto the actual
Green function.  All scalar and vector integral expressions are proved
integrable.  No kernel representation is assumed.
-/

noncomputable section

namespace FlowAnalysis.GreenLerayKernel

open Set MeasureTheory
open PhysicalStress PeriodicStationarity LocalCoreTransport ScalarConvolution
open GreenLerayProjection PeriodicGreenFunction GreenPotentialAnalytic
open PeriodicLogarithmicPotential PuncturedLattice GreenConvolutionAlgebra
open LocalConvolutionDerivatives

abbrev Plane := ℝ × ℝ

theorem dot_hessian_integrand_eq (h : Plane → Plane) (x : Plane)
    (hsep : ∀ y ∈ tsupport h, x - y ∈ offPoles 1 0) (e y : Plane) :
    GreenLogarithm.dot e (hessianColumn potential (x - y) (h y)) =
      fderiv ℝ (fun q => fderiv ℝ potential q (1, 0)) (x - y) e * (h y).1 +
      fderiv ℝ (fun q => fderiv ℝ potential q (0, 1)) (x - y) e * (h y).2 := by
  by_cases hy : h y = 0
  · simp [hy, GreenKernelDetection.hessianColumn_zero, GreenLogarithm.dot]
  · rw [dot_hessianColumn_coordinates
      (GreenKernelDetection.potential_contDiffAt_of_offPoles
        (hsep y (subset_tsupport h hy)))]
    ring

theorem first_component_kernel_integrable (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) (x : Plane)
    (hsep : ∀ y ∈ tsupport h, x - y ∈ offPoles 1 0) (e : Plane) :
    Integrable (fun y =>
      fderiv ℝ (fun q => fderiv ℝ potential q (1, 0)) (x - y) e * (h y).1) :=
  integrable_second_kernel_derivative (offPoles_isOpen (by norm_num) 0)
    potential_contDiffOn hh.fst.continuous (compactSupport_first hc) x
    (fun y hy => hsep y (ViscousProfiles.tsupport_first_subset h hy)) (1, 0) e

theorem second_component_kernel_integrable (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) (x : Plane)
    (hsep : ∀ y ∈ tsupport h, x - y ∈ offPoles 1 0) (e : Plane) :
    Integrable (fun y =>
      fderiv ℝ (fun q => fderiv ℝ potential q (0, 1)) (x - y) e * (h y).2) :=
  integrable_second_kernel_derivative (offPoles_isOpen (by norm_num) 0)
    potential_contDiffOn hh.snd.continuous (compactSupport_second hc) x
    (fun y hy => hsep y (ViscousProfiles.tsupport_second_subset h hy)) (0, 1) e

theorem hessian_pairing_integrable (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) (x : Plane)
    (hsep : ∀ y ∈ tsupport h, x - y ∈ offPoles 1 0) (e : Plane) :
    Integrable (fun y => GreenLogarithm.dot e (hessianColumn potential (x - y) (h y))) := by
  simp_rw [dot_hessian_integrand_eq h x hsep]
  exact (first_component_kernel_integrable h hh hc x hsep e).add
    (second_component_kernel_integrable h hh hc x hsep e)

theorem hessian_integrand_integrable (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) (x : Plane)
    (hsep : ∀ y ∈ tsupport h, x - y ∈ offPoles 1 0) :
    Integrable (fun y => hessianColumn potential (x - y) (h y)) := by
  have h₁ := hessian_pairing_integrable h hh hc x hsep (1, 0)
  have h₂ := hessian_pairing_integrable h hh hc x hsep (0, 1)
  simpa only [GreenLogarithm.dot, one_mul, zero_mul, add_zero, zero_add,
    Prod.mk.eta] using h₁.prodMk h₂

theorem integral_dot {F : Plane → Plane} (hF : Integrable F) (e : Plane) :
    (∫ y, GreenLogarithm.dot e (F y)) = GreenLogarithm.dot e (∫ y, F y) := by
  let L : Plane →L[ℝ] ℝ :=
    e.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + e.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  exact L.integral_comp_comm hF

/-- Every directional pairing of the actual physical projected field is
the corresponding genuine Hessian integral, with its exact coefficient. -/
theorem dot_projectedField_eq_kernel_integral (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) (x e : Plane)
    (hsep : ∀ y ∈ tsupport h, x - y ∈ offPoles 1 0) :
    GreenLogarithm.dot e (projectedField h x) = -(2 * Real.pi)⁻¹ *
      (∫ y, GreenLogarithm.dot e (hessianColumn potential (x - y) (h y))) := by
  rw [projectedField,
    SeparatedControlRegion.periodizeVector_eq_zero_of_support_avoids_poles x h
      (fun y hy => hsep y hy), zero_add, dot_planarGradient,
    fderiv_projectionPotential h hh hc]
  rw [second_directional_convolve_of_contDiffOn potential_locallyIntegrable
    (offPoles_isOpen (by norm_num) 0) potential_contDiffOn hh.fst
    (compactSupport_first hc) x
    (fun y hy => hsep y (ViscousProfiles.tsupport_first_subset h hy)) (1, 0) e]
  rw [second_directional_convolve_of_contDiffOn potential_locallyIntegrable
    (offPoles_isOpen (by norm_num) 0) potential_contDiffOn hh.snd
    (compactSupport_second hc) x
    (fun y hy => hsep y (ViscousProfiles.tsupport_second_subset h hy)) (0, 1) e]
  congr 1
  rw [← integral_add (first_component_kernel_integrable h hh hc x hsep e)
    (second_component_kernel_integrable h hh hc x hsep e)]
  apply integral_congr_ae
  filter_upwards with y
  exact (dot_hessian_integrand_eq h x hsep e y).symm

/-- The genuine vector representation used in global pointwise spanning.
The projected field on the left is already proved to be the actual full
Sobolev Leray projection of the periodized compact source, in every Hm. -/
theorem projectedField_eq_kernel_integral (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) (x : Plane)
    (hsep : ∀ y ∈ tsupport h, x - y ∈ offPoles 1 0) :
    projectedField h x = -(2 * Real.pi)⁻¹ •
      (∫ y, hessianColumn potential (x - y) (h y)) := by
  have hi := hessian_integrand_integrable h hh hc x hsep
  have h₁ := dot_projectedField_eq_kernel_integral h hh hc x (1, 0) hsep
  have h₂ := dot_projectedField_eq_kernel_integral h hh hc x (0, 1) hsep
  rw [integral_dot hi] at h₁ h₂
  apply Prod.ext
  · simpa only [GreenLogarithm.dot, one_mul, zero_mul, add_zero,
      Prod.smul_fst, smul_eq_mul] using h₁
  · simpa only [GreenLogarithm.dot, one_mul, zero_mul, zero_add,
      Prod.smul_snd, smul_eq_mul] using h₂

end FlowAnalysis.GreenLerayKernel
