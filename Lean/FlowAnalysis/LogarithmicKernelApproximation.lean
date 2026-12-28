module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LogarithmicKernelMass
public import FlowAnalysis.RegularizedLogarithm

@[expose] public section

/-!
# The actual logarithmic regularization kernel converges to 2*pi times delta

The kernel is the actual classical Laplacian calculated in
RegularizedLogarithm. Its normalization and integrability are proved
here using the independently computed polar mass and the genuine Haar
scaling formula. For every bounded continuous real test function,
dominated convergence after scaling proves the delta limit. In
particular no mass, integrability, or convergence assumption is supplied
for the kernel, and compact smooth tests are direct consequences.
-/

noncomputable section

namespace FlowAnalysis.LogarithmicKernelApproximation

open Set Filter MeasureTheory GreenLogarithm LogarithmicKernelMass RegularizedLogarithm
open scoped Topology

abbrev Plane := ℝ × ℝ

theorem regularizedKernel_one (p : Plane) : regularizedKernel 1 p = baseKernel p := by
  simp [regularizedKernel, baseKernel, add_comm]

/-- The exact two-dimensional scaling of the physical regularization. -/
theorem regularizedKernel_smul {ε : ℝ} (hε : ε ≠ 0) (p : Plane) :
    regularizedKernel ε (ε • p) = (ε ^ 2)⁻¹ * baseKernel p := by
  rw [regularizedKernel, squareRadius_smul]
  have hq : 1 + squareRadius p ≠ 0 := ne_of_gt (by dsimp [squareRadius]; positivity)
  have heq : ε ^ 2 * squareRadius p + ε ^ 2 = ε ^ 2 * (1 + squareRadius p) := by ring
  rw [heq, mul_pow]
  unfold baseKernel
  field_simp [hε, hq]

theorem regularizedKernel_eq_scaled {ε : ℝ} (hε : ε ≠ 0) (p : Plane) :
    regularizedKernel ε p = (ε ^ 2)⁻¹ * baseKernel (ε⁻¹ • p) := by
  simpa only [smul_smul, mul_inv_cancel₀ hε, one_smul] using
    regularizedKernel_smul hε (ε⁻¹ • p)

theorem regularizedKernel_integrable {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (regularizedKernel ε) := by
  have hi := (baseKernel_integrable.comp_smul (inv_ne_zero hε)).const_mul ((ε ^ 2)⁻¹)
  exact hi.congr (Eventually.of_forall (fun p => (regularizedKernel_eq_scaled hε p).symm))

/-- The exact change of variables holds for the actual Bochner integrals. -/
theorem integral_regularizedKernel_mul_scale {ε : ℝ} (hε : ε ≠ 0) (φ : Plane → ℝ) :
    (∫ p, regularizedKernel ε p * φ p) = ∫ p, baseKernel p * φ (ε • p) := by
  have hs := Measure.integral_comp_smul (volume : Measure Plane)
    (fun p => regularizedKernel ε p * φ p) ε
  have hd : Module.finrank ℝ Plane = 2 := by simp [Plane, Module.finrank_prod]
  rw [hd, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε)), smul_eq_mul] at hs
  have he : (fun p : Plane => regularizedKernel ε (ε • p) * φ (ε • p)) =
      fun p => (ε ^ 2)⁻¹ * (baseKernel p * φ (ε • p)) := by
    funext p
    rw [regularizedKernel_smul hε]
    ring
  rw [he, integral_const_mul] at hs
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hε)) hs).symm

theorem integral_regularizedKernel {ε : ℝ} (hε : ε ≠ 0) :
    (∫ p : Plane, regularizedKernel ε p) = 2 * Real.pi := by
  simpa only [mul_one, baseKernel_integral] using
    integral_regularizedKernel_mul_scale hε (fun _ => (1 : ℝ))

theorem regularizedKernel_mul_integrable {ε : ℝ} (hε : ε ≠ 0)
    (φ : Plane → ℝ) (hφ : Continuous φ) {C : ℝ} (hb : ∀ p, ‖φ p‖ ≤ C) :
    Integrable (fun p => regularizedKernel ε p * φ p) := by
  exact (regularizedKernel_integrable hε).mul_bdd hφ.aestronglyMeasurable
    (Eventually.of_forall hb)

/-- Dominated convergence is applied to a fixed integrable kernel, after
scaling. The test need only be globally bounded and continuous. -/
theorem tendsto_integral_baseKernel_smul (φ : Plane → ℝ) (hφ : Continuous φ)
    {C : ℝ} (hb : ∀ p, ‖φ p‖ ≤ C) :
    Tendsto (fun ε : ℝ => ∫ p, baseKernel p * φ (ε • p)) (𝓝 0)
      (𝓝 (2 * Real.pi * φ 0)) := by
  have hd : Tendsto (fun ε : ℝ => ∫ p, baseKernel p * φ (ε • p)) (𝓝 0)
      (𝓝 (∫ p, baseKernel p * φ 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖baseKernel p‖ * C)
    · refine Eventually.of_forall fun ε => ?_
      have hbase := baseKernel_continuous
      have hc : Continuous (fun p : Plane => baseKernel p * φ (ε • p)) := by fun_prop
      exact hc.aestronglyMeasurable
    · exact Eventually.of_forall (fun ε => Eventually.of_forall (fun p => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb (ε • p)) (norm_nonneg _)))
    · exact baseKernel_integrable.norm.mul_const C
    · filter_upwards [] with p
      have hc : ContinuousAt (fun ε : ℝ => φ (ε • p)) 0 :=
        hφ.continuousAt.comp ((continuous_id.smul continuous_const).continuousAt)
      simpa only [zero_smul] using tendsto_const_nhds.mul hc.tendsto
  simpa only [integral_mul_const, baseKernel_integral] using hd

/-- The actual regularized Laplacian tends to the correctly normalized
point mass as epsilon tends to zero through positive values. -/
theorem tendsto_integral_regularizedKernel_mul (φ : Plane → ℝ) (hφ : Continuous φ)
    {C : ℝ} (hb : ∀ p, ‖φ p‖ ≤ C) :
    Tendsto (fun ε : ℝ => ∫ p, regularizedKernel ε p * φ p) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * φ 0)) := by
  have ht : Tendsto (fun ε : ℝ => ∫ p, baseKernel p * φ (ε • p)) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * φ 0)) :=
    (tendsto_integral_baseKernel_smul φ hφ hb).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_regularizedKernel_mul_scale (ne_of_gt hε) φ).symm

theorem tendsto_integral_regularizedKernel_mul_compact (φ : Plane → ℝ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ p, regularizedKernel ε p * φ p) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * φ 0)) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ
  exact tendsto_integral_regularizedKernel_mul φ hφ hC

theorem tendsto_integral_regularizedKernel_mul_smooth_compact (φ : Plane → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ p, regularizedKernel ε p * φ p) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * φ 0)) :=
  tendsto_integral_regularizedKernel_mul_compact φ hφ.continuous hc

end FlowAnalysis.LogarithmicKernelApproximation
