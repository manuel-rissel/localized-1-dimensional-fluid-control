module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodizedLogarithmicDistribution
public import FlowAnalysis.LogarithmicNormalization
public import FlowAnalysis.IntegrablePeriodization
public import FlowAnalysis.ScalarConvolution

@[expose] public section

/-!
# The constructed periodic Green function as a weak fundamental solution

The potential constructed in `PeriodicLogarithmicPotential` satisfies the
exact weak normalization.  All products with compact smooth tests are genuine
integrable functions.  Convolution with a smooth compact source is
globally smooth, genuinely periodic, and solves the physical Poisson
equation with the mean mode removed.  In particular, the PDE is derived
from the weak identity and is not an assumed property of the convolution.
-/

noncomputable section

namespace FlowAnalysis.PeriodicGreenFunction

open Set Filter MeasureTheory
open scoped Topology
open Periodization PlanarHarmonic LogarithmicParametrix LogarithmicDistribution
open CompactLaplacianIntegration PeriodizedLogarithmicDistribution
open PeriodicLogarithmicPotential ScalarConvolution

abbrev Plane := ℝ × ℝ

theorem potential_locallyIntegrable : LocallyIntegrable potential :=
  (IntegrablePeriodization.locallyIntegrable_periodize zero_lt_one
    (truncatedLog_locallyIntegrable cutoff) (truncatedLog_hasCompactSupport cutoff)).add
    correction_contDiff.continuous.locallyIntegrable

theorem potential_mul_test_integrable {φ : Plane → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => potential p * φ p) := by
  simpa only [smul_eq_mul] using
    potential_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ hc

/-- The exact weak equation on the plane is the lattice of point masses
minus the unit-density background, with the common factor 2 pi. -/
theorem integral_potential_laplacian (φ : Plane → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ p, potential p * coordinateLaplacian φ p) =
      2 * Real.pi * (periodize 1 φ 0 - ∫ p, φ p) := by
  have hDc := coordinateLaplacian_hasCompactSupport hφ hc
  have hDs := (coordinateLaplacian_contDiff hφ).continuous
  have hlogI : Integrable (fun p => periodize 1 (truncatedLog cutoff) p *
      coordinateLaplacian φ p) := by
    simpa only [smul_eq_mul] using
      (IntegrablePeriodization.locallyIntegrable_periodize zero_lt_one
        (truncatedLog_locallyIntegrable cutoff) (truncatedLog_hasCompactSupport cutoff)
        ).integrable_smul_right_of_hasCompactSupport hDs hDc
  have hcorI : Integrable (fun p => correction p * coordinateLaplacian φ p) :=
    (correction_contDiff.continuous.mul hDs).integrable_of_hasCompactSupport hDc.mul_left
  have hresI : Integrable (fun p => periodicResidual p * φ p) :=
    (periodicResidual_contDiff.continuous.mul hφ.continuous
      ).integrable_of_hasCompactSupport hc.mul_left
  have hφI : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  change (∫ p, (periodize 1 (truncatedLog cutoff) p + correction p) *
    coordinateLaplacian φ p) = _
  simp_rw [add_mul]
  rw [integral_add hlogI hcorI,
    integral_periodizedLog_laplacian zero_lt_one cutoff φ hφ hc,
    integral_mul_coordinateLaplacian correction φ correction_contDiff hφ hc]
  simp_rw [correction_laplacian, sub_mul]
  rw [integral_sub (hφI.const_mul _) hresI, integral_const_mul,
    LogarithmicNormalization.laplacianConstant_eq_neg_two_pi]
  change 2 * Real.pi * periodize 1 φ 0 + (∫ p, periodicResidual p * φ p) +
      (-(2 * Real.pi) * (∫ p, φ p) - ∫ p, periodicResidual p * φ p) = _
  ring

theorem periodize_reflected_at_zero (f : Plane → ℝ) (a : Plane) :
    periodize 1 (fun p => f (a - p)) 0 = periodize 1 f a := by
  unfold periodize
  simp only [zero_add]
  have hs (n : Lattice) : a - shift 1 n = a + shift 1 (-n) := by
    ext <;> simp [shift, sub_eq_add_neg]
  simp_rw [hs]
  exact finsum_comp_equiv (Equiv.neg Lattice) (f := fun n => f (a + shift 1 n))

theorem potential_convolution_contDiff (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ContDiff ℝ (⊤ : ℕ∞) (convolve potential f) :=
  convolve_contDiff potential_locallyIntegrable hf hc

theorem potential_convolution_periodic (f : Plane → ℝ) (p : Plane) (n : Lattice) :
    convolve potential f (p + shift 1 n) = convolve potential f p :=
  convolve_periodic_left (fun q => potential_periodic q n) p

/-- This is the actual pointwise Poisson equation for the genuine smooth
convolution.  The source is periodized, and its actual integral supplies
the removed constant mode. -/
theorem potential_convolution_laplacian (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (a : Plane) :
    coordinateLaplacian (convolve potential f) a =
      2 * Real.pi * (periodize 1 f a - ∫ p, f p) := by
  rw [coordinateLaplacian_convolve potential_locallyIntegrable hf hc]
  have hfr : ContDiff ℝ (⊤ : ℕ∞) (fun p => f (a - p)) :=
    hf.comp (contDiff_const.sub contDiff_id)
  have hcr : HasCompactSupport (fun p => f (a - p)) :=
    hc.comp_homeomorph (Homeomorph.subLeft a)
  have h := integral_potential_laplacian (fun p => f (a - p)) hfr hcr
  simp only [coordinateLaplacian_reflected hf, periodize_reflected_at_zero,
    integral_sub_left_eq_self f volume a] at h
  exact h

end FlowAnalysis.PeriodicGreenFunction
