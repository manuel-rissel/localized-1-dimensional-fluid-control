module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LogarithmicDistribution

@[expose] public section

/-!
# The weak equation for the actual periodized logarithmic potential

Compact support reduces each pairing with a test to one explicitly finite
sum of lattice translates.  Thus periodization of the compact logarithmic
fundamental solution gives an actual lattice of point masses.  Adding the
smooth Fourier correction cancels the periodized residual exactly.
-/

noncomputable section

namespace FlowAnalysis.PeriodizedLogarithmicDistribution

open Set Filter MeasureTheory
open scoped Topology
open Periodization PlanarHarmonic LogarithmicParametrix LogarithmicDistribution
open CompactLaplacianIntegration

abbrev Plane := ℝ × ℝ

theorem coordinateLaplacian_sub_right (φ : Plane → ℝ) (a p : Plane) :
    coordinateLaplacian (fun q => φ (q - a)) p = coordinateLaplacian φ (p - a) := by
  simp only [coordinateLaplacian, iteratedFDeriv_comp_sub]

theorem periodize_mul_eq_finite_sum {L B A : ℝ} (hL : 0 < L) {f g : Plane → ℝ}
    (hf : ∀ p, f p ≠ 0 → ‖p‖ ≤ B) (hg : ∀ p, g p ≠ 0 → ‖p‖ ≤ A) (p : Plane) :
    periodize L f p * g p =
      ∑ n ∈ activeIndices hL B A, f (p + shift L n) * g p := by
  by_cases hz : g p = 0
  · simp [hz]
  · rw [periodize_eq_sum_of_support_bound hL hf (hg p hz), Finset.sum_mul]

theorem integral_periodize_mul_finite_sum {L B A : ℝ} (hL : 0 < L)
    {f g : Plane → ℝ} (hf : ∀ p, f p ≠ 0 → ‖p‖ ≤ B)
    (hg : ∀ p, g p ≠ 0 → ‖p‖ ≤ A)
    (hi : ∀ n : Lattice, Integrable (fun p => f (p + shift L n) * g p)) :
    (∫ p, periodize L f p * g p) =
      ∑ n ∈ activeIndices hL B A, ∫ p, f (p + shift L n) * g p := by
  simp_rw [periodize_mul_eq_finite_sum hL hf hg]
  exact integral_finsetSum _ (fun n _ => hi n)

theorem integral_translate_mul (f g : Plane → ℝ) (a : Plane) :
    (∫ p, f (p + a) * g p) = ∫ p, f p * g (p - a) := by
  have h := integral_sub_right_eq_self (μ := volume) (fun p => f (p + a) * g p) a
  simpa only [sub_add_cancel] using h.symm

theorem integral_translated_truncatedLog_laplacian
    (b : ContDiffBump (0 : Plane)) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (a : Plane) :
    (∫ p, truncatedLog b (p + a) * coordinateLaplacian φ p) =
      2 * Real.pi * φ (-a) + ∫ p, residual b (p + a) * φ p := by
  rw [integral_translate_mul, integral_translate_mul]
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p => φ (p - a)) :=
    hφ.comp (contDiff_id.sub contDiff_const)
  have hcs : HasCompactSupport (fun p => φ (p - a)) := by
    simpa only [Function.comp_def, sub_eq_add_neg, Homeomorph.coe_addRight] using
      hc.comp_homeomorph (Homeomorph.addRight (-a))
  have h := integral_truncatedLog_laplacian b (fun p => φ (p - a)) hs hcs
  simpa only [coordinateLaplacian_sub_right, zero_sub] using h

theorem sum_test_neg_shift {L B A : ℝ} (hL : 0 < L) (hB : 0 ≤ B)
    {φ : Plane → ℝ} (hφ : ∀ p, φ p ≠ 0 → ‖p‖ ≤ A) :
    (∑ n ∈ activeIndices hL B A, φ (-shift L n)) = periodize L φ 0 := by
  have hfin : (∑ᶠ n : Lattice, φ (-shift L n)) =
      ∑ n ∈ activeIndices hL B A, φ (-shift L n) := by
    apply finsum_eq_sum_of_support_subset
    intro n hn
    apply (finite_bounded_shifts hL (B + A)).mem_toFinset.mpr
    have hbound := hφ (-shift L n) hn
    rw [norm_neg] at hbound
    change ‖shift L n‖ ≤ B + A
    linarith
  rw [← hfin]
  change _ = ∑ᶠ n : Lattice, φ (0 + shift L n)
  simp only [zero_add]
  have hs (n : Lattice) : shift L (-n) = -shift L n := by ext <;> simp [shift]
  simp_rw [← hs]
  exact finsum_comp_equiv (Equiv.neg Lattice) (f := fun n => φ (shift L n))

/-- Every point mass and every regular residual term is obtained by a
finite sum on the support of the test.  No interchange with a conditionally
convergent lattice series occurs. -/
theorem integral_periodizedLog_laplacian {L : ℝ} (hL : 0 < L)
    (b : ContDiffBump (0 : Plane)) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ p, periodize L (truncatedLog b) p * coordinateLaplacian φ p) =
      2 * Real.pi * periodize L φ 0 + ∫ p, periodize L (residual b) p * φ p := by
  obtain ⟨A, hA⟩ := exists_support_bound hc
  have hDA : ∀ p, coordinateLaplacian φ p ≠ 0 → ‖p‖ ≤ A := by
    intro p hp
    have hclosed : tsupport φ ⊆ Metric.closedBall (0 : Plane) A := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro q hq
      simpa only [Metric.mem_closedBall, dist_zero_right] using hA q hq
    simpa only [Metric.mem_closedBall, dist_zero_right] using hclosed
      (LogarithmicParametrix.coordinateLaplacian_tsupport_subset φ
        (subset_tsupport _ hp))
  have hDi := (coordinateLaplacian_contDiff hφ).continuous
  have hDc := coordinateLaplacian_hasCompactSupport hφ hc
  have hiLog (n : Lattice) :
      Integrable (fun p => truncatedLog b (p + shift L n) * coordinateLaplacian φ p) := by
    have ht := ((truncatedLog_integrable b).comp_add_right (shift L n)).locallyIntegrable
    simpa only [smul_eq_mul] using
      ht.integrable_smul_right_of_hasCompactSupport hDi hDc
  have hiR (n : Lattice) : Integrable (fun p => residual b (p + shift L n) * φ p) :=
    (((residual_contDiff b).continuous.comp (continuous_id.add continuous_const)).mul
      hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  rw [integral_periodize_mul_finite_sum hL (truncatedLog_support_bound b) hDA hiLog,
    integral_periodize_mul_finite_sum hL (residual_support_bound b) hA hiR]
  simp_rw [integral_translated_truncatedLog_laplacian b φ hφ hc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_test_neg_shift hL b.rOut_pos.le hA]

end FlowAnalysis.PeriodizedLogarithmicDistribution
