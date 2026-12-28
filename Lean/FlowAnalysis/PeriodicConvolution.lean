module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Periodization

@[expose] public section

/-!
# Actual periodization commutes with the compact-kernel convolution

The sum/integral interchange is proved by finding one finite set of lattice
indices for the whole support of the integration kernel. Every integral is
proved integrable from continuity, boundedness and actual kernel integrability.
Thus the result does not assume an interchange of infinite sums or a torus
convolution identification.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace FlowAnalysis.PeriodicConvolution

open FlowAnalysis.Periodization FlowAnalysis.Concentration

abbrev Plane := ℝ × ℝ

theorem support_bound_testConvolution {B C : ℝ} {φ K : Plane → ℝ}
    (hφ : ∀ p, φ p ≠ 0 → ‖p‖ ≤ B) (hK : ∀ p, K p ≠ 0 → ‖p‖ ≤ C) :
    ∀ p, testConvolution φ K volume p ≠ 0 → ‖p‖ ≤ B + C := by
  intro p hp
  by_contra hnot
  apply hp
  apply integral_eq_zero_of_ae
  filter_upwards [] with y
  by_cases hy : K y = 0
  · simp [hy]
  have hz : φ (p - y) = 0 := by
    by_contra hz
    apply hnot
    calc
      ‖p‖ = ‖(p - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖p - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ B + C := add_le_add (hφ _ hz) (hK _ hy)
  simp [hz]

theorem hasCompactSupport_testConvolution {φ K : Plane → ℝ}
    (hφ : HasCompactSupport φ) (hK : HasCompactSupport K) :
    HasCompactSupport (testConvolution φ K volume) := by
  obtain ⟨B, hB⟩ := exists_support_bound hφ
  obtain ⟨C, hC⟩ := exists_support_bound hK
  exact hasCompactSupport_of_support_bound (support_bound_testConvolution hB hC)

theorem integrable_periodized_testConvolution {L : ℝ} (hL : 0 < L)
    {φ K : Plane → ℝ} (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hK : Integrable K) (x : Plane) :
    Integrable (fun y => periodize L φ (x - y) * K y) := by
  obtain ⟨B, hB⟩ := exists_support_bound hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  exact integrable_testConvolution (contDiff_periodize hL hc hφ).continuous
    (norm_periodize_le hL hB hC) hK x

/-- Periodizing the actual planar convolution equals integrating the actual
periodized test against the original compactly supported kernel. -/
theorem periodize_testConvolution {L : ℝ} (hL : 0 < L) {φ K : Plane → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hK : Integrable K) (hKc : HasCompactSupport K) :
    periodize L (testConvolution φ K volume) =
      testConvolution (periodize L φ) K volume := by
  classical
  obtain ⟨B, hB⟩ := exists_support_bound hc
  obtain ⟨C, hC⟩ := exists_support_bound hKc
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous hφ.continuous
  funext x
  let S := activeIndices hL (B + C) ‖x‖
  have hconv : periodize L (testConvolution φ K volume) x =
      ∑ n ∈ S, testConvolution φ K volume (x + shift L n) :=
    periodize_eq_sum_of_support_bound hL (support_bound_testConvolution hB hC) le_rfl
  have hsum : ∀ y, periodize L φ (x - y) * K y =
      ∑ n ∈ S, φ ((x + shift L n) - y) * K y := by
    intro y
    by_cases hy : K y = 0
    · simp [hy]
    have hsub : Function.support (fun n : Lattice => φ ((x - y) + shift L n)) ⊆
        (S : Set Lattice) := by
      intro n hn
      apply (finite_bounded_shifts hL ((B + C) + ‖x‖)).mem_toFinset.mpr
      change ‖shift L n‖ ≤ (B + C) + ‖x‖
      have hx : ‖x - y‖ ≤ ‖x‖ + C := (norm_sub_le x y).trans
        (add_le_add_right (hC y hy) ‖x‖)
      have hn' := norm_shift_le_of_support hB hx hn
      linarith
    rw [periodize, finsum_eq_sum_of_support_subset _ hsub, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    congr 2
    abel
  rw [hconv]
  change (∑ n ∈ S, ∫ y, φ ((x + shift L n) - y) * K y) =
    ∫ y, periodize L φ (x - y) * K y
  have hint : ∀ n ∈ S, Integrable (fun y => φ ((x + shift L n) - y) * K y) :=
    fun n _ => integrable_testConvolution hφ.continuous hD hK (x + shift L n)
  rw [← integral_finsetSum S hint]
  exact integral_congr_ae (Eventually.of_forall (fun y => (hsum y).symm))

end FlowAnalysis.PeriodicConvolution
