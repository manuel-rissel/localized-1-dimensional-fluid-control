module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.CompactLaplacianIntegration
public import FlowAnalysis.LogarithmIntegralLimit
public import FlowAnalysis.LogarithmicKernelApproximation
public import FlowAnalysis.SmoothLogarithmicRemainder

@[expose] public section

/-!
# The actual weak logarithmic fundamental-solution identity

The logarithmic singularity is locally integrable.  Its weak Laplacian is
the point mass of weight 2 pi, as proved by smooth regularization, actual
integration by parts, and the two independently justified integral limits.
No distributional equation is assumed.  Removing the smooth complementary
part gives the corresponding identity for the compact logarithmic
parametrix and its already defined smooth residual.
-/

noncomputable section

namespace FlowAnalysis.LogarithmicDistribution

open Set Filter MeasureTheory
open scoped Topology
open Periodization PlanarHarmonic GreenLogarithm LogarithmicParametrix
open RegularizedLogarithm CompactLaplacianIntegration LogarithmIntegralLimit
open LogarithmicKernelApproximation SmoothLogarithmicRemainder

abbrev Plane := ℝ × ℝ

/-- The fundamental-solution identity uses genuine Lebesgue integrals
and the actual iterated Frechet derivative defining the Laplacian. -/
theorem integral_logRadius_laplacian (φ : Plane → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ p, logRadius p * coordinateLaplacian φ p) = 2 * Real.pi * φ 0 := by
  have hleft := tendsto_integral_regularizedLog_mul_pos
    (coordinateLaplacian_contDiff hφ).continuous
    (coordinateLaplacian_hasCompactSupport hφ hc)
  have hright := tendsto_integral_regularizedKernel_mul_smooth_compact φ hφ hc
  have heq : (fun ε : ℝ => ∫ p, regularizedLog ε p * coordinateLaplacian φ p)
      =ᶠ[𝓝[>] 0] (fun ε : ℝ => ∫ p, regularizedKernel ε p * φ p) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_regularizedLog_laplacian hε φ hφ hc
  exact tendsto_nhds_unique hleft (hright.congr' heq.symm)

theorem truncatedLog_integrable (b : ContDiffBump (0 : Plane)) :
    Integrable (truncatedLog b) := by
  unfold truncatedLog
  simpa only [smul_eq_mul] using
    logRadius_locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (b.contDiff (n := (⊤ : ℕ∞))).continuous b.hasCompactSupport

theorem truncatedLog_locallyIntegrable (b : ContDiffBump (0 : Plane)) :
    LocallyIntegrable (truncatedLog b) := (truncatedLog_integrable b).locallyIntegrable

theorem truncatedLog_mul_test_integrable (b : ContDiffBump (0 : Plane))
    {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => truncatedLog b p * φ p) := by
  simpa only [smul_eq_mul] using
    (truncatedLog_locallyIntegrable b).integrable_smul_right_of_hasCompactSupport hφ hc

theorem integral_regularPart_laplacian (b : ContDiffBump (0 : Plane))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ p, regularPart b p * coordinateLaplacian φ p) =
      -(∫ p, residual b p * φ p) := by
  rw [integral_mul_coordinateLaplacian _ _ (regularPart_contDiff b) hφ hc]
  simp_rw [regularPart_laplacian, neg_mul]
  rw [integral_neg]

/-- The compact parametrix has exactly one point mass and the explicitly
constructed smooth residual; all integrals are justified independently. -/
theorem integral_truncatedLog_laplacian (b : ContDiffBump (0 : Plane))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ p, truncatedLog b p * coordinateLaplacian φ p) =
      2 * Real.pi * φ 0 + ∫ p, residual b p * φ p := by
  have hDc := coordinateLaplacian_hasCompactSupport hφ hc
  have hDs := (coordinateLaplacian_contDiff hφ).continuous
  have hsplit : (∫ p, logRadius p * coordinateLaplacian φ p) =
      (∫ p, truncatedLog b p * coordinateLaplacian φ p) +
      ∫ p, regularPart b p * coordinateLaplacian φ p := by
    rw [← integral_add (truncatedLog_mul_test_integrable b hDs hDc)
      (regularPart_mul_test_integrable b hDs hDc)]
    apply integral_congr_ae
    filter_upwards with p
    rw [← add_mul, truncatedLog_add_regularPart]
  rw [integral_logRadius_laplacian φ hφ hc,
    integral_regularPart_laplacian b φ hφ hc] at hsplit
  linarith

end FlowAnalysis.LogarithmicDistribution
