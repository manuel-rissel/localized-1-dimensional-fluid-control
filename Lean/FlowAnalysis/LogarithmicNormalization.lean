module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LogarithmicDistribution
public import FlowAnalysis.PeriodicLogarithmicPotential
public import FlowAnalysis.PeriodizationUnfolding

@[expose] public section

/-!
# Exact normalization of the logarithmic residual and periodic potential

A genuine compact smooth test is identically one on a neighborhood of
the compact parametrix support.  The proved weak logarithmic identity then
determines the residual's integral as -2*pi.  Actual lattice unfolding and
the normalized Haar/cell identity determine the already constructed
periodic potential's classical Laplacian constant as the same number.
No residual mass or normalization constant is supplied as a hypothesis.
-/

noncomputable section

namespace FlowAnalysis.LogarithmicNormalization

open Set Filter MeasureTheory
open scoped Topology
open PlanarHarmonic LogarithmicParametrix LogarithmicDistribution
open SingularPeriodization RealPeriodicPoisson Periodization PeriodizationUnfolding

abbrev Plane := ℝ × ℝ

/-- A compact smooth test with a strict unit margin beyond the original
parametrix support. -/
def normalizationTest (b : ContDiffBump (0 : Plane)) : ContDiffBump (0 : Plane) :=
  ⟨b.rOut + 1, b.rOut + 2, by have := b.rOut_pos; linarith, by linarith⟩

theorem normalizationTest_eq_one (b : ContDiffBump (0 : Plane)) {p : Plane}
    (hp : ‖p‖ ≤ b.rOut) : normalizationTest b p = 1 := by
  apply (normalizationTest b).one_of_mem_closedBall
  change dist p (0 : Plane) ≤ b.rOut + 1
  rw [dist_zero_right]
  linarith

theorem normalizationTest_laplacian_eq_zero (b : ContDiffBump (0 : Plane)) {p : Plane}
    (hp : ‖p‖ ≤ b.rOut) : coordinateLaplacian (normalizationTest b) p = 0 := by
  have hi : p ∈ Metric.ball (0 : Plane) (normalizationTest b).rIn := by
    change dist p (0 : Plane) < b.rOut + 1
    rw [dist_zero_right]
    linarith
  have hg := (normalizationTest b).eventuallyEq_one_of_mem_ball hi
  rw [coordinateLaplacian_congr_germ hg]
  change coordinateLaplacian (fun _ : Plane => (1 : ℝ)) p = 0
  rw [coordinateLaplacian_eq_directional _ _ contDiffAt_const]
  simp

/-- Testing the actual compact logarithmic distribution with one near
its entire support determines the residual mass with its exact sign. -/
theorem integral_residual (b : ContDiffBump (0 : Plane)) :
    (∫ p, residual b p) = -(2 * Real.pi) := by
  have hL : (∫ p, truncatedLog b p * coordinateLaplacian (normalizationTest b) p) = 0 := by
    apply integral_eq_zero_of_ae
    apply Filter.Eventually.of_forall
    intro p
    change truncatedLog b p * coordinateLaplacian (normalizationTest b) p = 0
    by_cases hp : truncatedLog b p = 0
    · rw [hp, zero_mul]
    · rw [normalizationTest_laplacian_eq_zero b (truncatedLog_support_bound b p hp), mul_zero]
  have hR : (∫ p, residual b p * normalizationTest b p) = ∫ p, residual b p := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro p
    change residual b p * normalizationTest b p = residual b p
    by_cases hp : residual b p = 0
    · rw [hp, zero_mul]
    · rw [normalizationTest_eq_one b (residual_support_bound b p hp), mul_one]
  have h0 : normalizationTest b (0 : Plane) = 1 :=
    normalizationTest_eq_one b (by simpa only [norm_zero] using b.rOut_pos.le)
  have hw := integral_truncatedLog_laplacian b (normalizationTest b)
    (normalizationTest b).contDiff (normalizationTest b).hasCompactSupport
  rw [hL, hR, h0, mul_one] at hw
  linarith

/-- The zero Fourier mode is the actual integral of the compact residual,
by the proved unit-cell unfolding theorem; no support-size restriction is
required for this identity. -/
theorem realMean_periodized_residual (b : ContDiffBump (0 : Plane)) :
    realMean (periodize 1 (residual b)) (periodizedResidual_contDiff zero_lt_one b)
      (periodize_shift 1 (residual b)) = -(2 * Real.pi) := by
  rw [realMean_eq_cell _ _ _ 0 0,
    integral_periodize_closedCell (residual_contDiff b).continuous
      (residual_hasCompactSupport b) 0 0, integral_residual]

/-- Exact normalization of the constant in the constructed
periodic logarithmic potential. -/
theorem laplacianConstant_eq_neg_two_pi :
    PeriodicLogarithmicPotential.laplacianConstant = -(2 * Real.pi) :=
  realMean_periodized_residual PeriodicLogarithmicPotential.cutoff

theorem potential_laplacian {p : Plane} (hp : p ∈ PuncturedLattice.offPoles 1 0) :
    coordinateLaplacian PeriodicLogarithmicPotential.potential p = -(2 * Real.pi) := by
  rw [PeriodicLogarithmicPotential.potential_laplacian hp, laplacianConstant_eq_neg_two_pi]

end FlowAnalysis.LogarithmicNormalization
