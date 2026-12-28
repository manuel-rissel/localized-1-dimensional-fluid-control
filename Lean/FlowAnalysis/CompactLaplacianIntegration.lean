module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RegularizedLogarithm
public import FlowAnalysis.CompactMomentum
public import FlowAnalysis.PlanarHarmonic

@[expose] public section

/-!
# Twice integrating the actual planar Laplacian by parts

For globally smooth f and a compactly supported smooth test phi, every
product needed for integration by parts is integrable: its compact factor
is phi or an actual derivative of phi.  Applying the genuine Frechet
integration-by-parts theorem twice in each coordinate proves
integral f Delta phi = integral (Delta f) phi.

The final specialization identifies the regularized logarithm's test
Laplacian with its actual positive kernel.  Neither output integrability
nor an equation for the regularization is supplied as a premise.
-/

noncomputable section

namespace FlowAnalysis.CompactLaplacianIntegration

open MeasureTheory PlanarHarmonic

abbrev Plane := ℝ × ℝ

theorem fderiv_apply_contDiff {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (d : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ f p d) :=
  (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp (hf.fderiv_right (by simp))

/-- One genuine integration by parts.  All three integrability conditions
of the general theorem follow here from continuity and compact support. -/
theorem integral_mul_directional (f φ : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (d : Plane) :
    (∫ p, f p * fderiv ℝ φ p d) = -(∫ p, fderiv ℝ f p d * φ p) := by
  have hDf := fderiv_apply_contDiff hf d
  have hDφ := fderiv_apply_contDiff hφ d
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Plane))
    ((hDf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul hDφ.continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ d).mul_left)
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun p _ => hf.differentiable (by simp) p) (fun p _ => hφ.differentiable (by simp) p)

/-- Two applications give a positive sign for the second derivative.
The intermediate first derivative of the test is still compactly supported. -/
theorem integral_mul_second_directional (f φ : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (d : Plane) :
    (∫ p, f p * fderiv ℝ (fun q => fderiv ℝ φ q d) p d) =
      ∫ p, fderiv ℝ (fun q => fderiv ℝ f q d) p d * φ p := by
  rw [integral_mul_directional f (fun q => fderiv ℝ φ q d)
      hf (fderiv_apply_contDiff hφ d) (hc.fderiv_apply ℝ d) d,
    integral_mul_directional (fun q => fderiv ℝ f q d) φ
      (fderiv_apply_contDiff hf d) hφ hc d, neg_neg]

theorem coordinateLaplacian_contDiff {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateLaplacian f) := by
  have heq : coordinateLaplacian f = fun p =>
      fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (0, 1) :=
    funext (fun p => coordinateLaplacian_eq_directional f p
      (contDiff_infty.mp hf 2).contDiffAt)
  rw [heq]
  exact (fderiv_apply_contDiff (fderiv_apply_contDiff hf (1, 0)) (1, 0)).add
    (fderiv_apply_contDiff (fderiv_apply_contDiff hf (0, 1)) (0, 1))

theorem coordinateLaplacian_hasCompactSupport {φ : Plane → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    HasCompactSupport (coordinateLaplacian φ) := by
  have heq : coordinateLaplacian φ = fun p =>
      fderiv ℝ (fun q => fderiv ℝ φ q (1, 0)) p (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ φ q (0, 1)) p (0, 1) :=
    funext (fun p => coordinateLaplacian_eq_directional φ p
      (contDiff_infty.mp hφ 2).contDiffAt)
  rw [heq]
  exact ((hc.fderiv_apply ℝ (1, 0)).fderiv_apply ℝ (1, 0)).add
    ((hc.fderiv_apply ℝ (0, 1)).fderiv_apply ℝ (0, 1))

/-- The actual Euclidean coordinate Laplacian is symmetric against every
compactly supported smooth test on the physical plane. -/
theorem integral_mul_coordinateLaplacian (f φ : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    (∫ p, f p * coordinateLaplacian φ p) = ∫ p, coordinateLaplacian f p * φ p := by
  have hiL (d : Plane) :
      Integrable (fun p => f p * fderiv ℝ (fun q => fderiv ℝ φ q d) p d) :=
    (hf.continuous.mul
      (fderiv_apply_contDiff (fderiv_apply_contDiff hφ d) d).continuous).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ d).fderiv_apply ℝ d).mul_left
  have hiR (d : Plane) :
      Integrable (fun p => fderiv ℝ (fun q => fderiv ℝ f q d) p d * φ p) :=
    ((fderiv_apply_contDiff (fderiv_apply_contDiff hf d) d).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  simp_rw [coordinateLaplacian_eq_directional φ _ (contDiff_infty.mp hφ 2).contDiffAt,
    coordinateLaplacian_eq_directional f _ (contDiff_infty.mp hf 2).contDiffAt,
    mul_add, add_mul]
  rw [integral_add (hiL (1, 0)) (hiL (0, 1)),
    integral_add (hiR (1, 0)) (hiR (0, 1)),
    integral_mul_second_directional f φ hf hφ hc (1, 0),
    integral_mul_second_directional f φ hf hφ hc (0, 1)]

end FlowAnalysis.CompactLaplacianIntegration

namespace FlowAnalysis.RegularizedLogarithm

open MeasureTheory PlanarHarmonic CompactLaplacianIntegration GreenLogarithm

/-- The positive approximate-identity kernel is the genuine coordinate
Laplacian of the globally smooth regularized logarithm. -/
theorem coordinateLaplacian_regularizedLog {ε : ℝ} (hε : 0 < ε) (p : Plane) :
    coordinateLaplacian (regularizedLog ε) p = regularizedKernel ε p := by
  have hq := (denominator_pos hε p).ne'
  rw [coordinateLaplacian_eq_directional _ _
    (contDiff_infty.mp (regularizedLog_contDiff hε) 2).contDiffAt]
  simp only [fderiv_fderiv_regularizedLog hε, dot,
    mul_zero, mul_one, add_zero, zero_add]
  unfold regularizedKernel
  field_simp
  dsimp [squareRadius]
  ring


theorem regularizedLog_laplacian_integrable {ε : ℝ} (hε : 0 < ε)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => regularizedLog ε p * coordinateLaplacian φ p) :=
  ((regularizedLog_contDiff hε).continuous.mul (coordinateLaplacian_contDiff hφ).continuous).integrable_of_hasCompactSupport (coordinateLaplacian_hasCompactSupport hφ hc).mul_left

theorem regularizedKernel_test_integrable {ε : ℝ} (hε : 0 < ε)
    {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => regularizedKernel ε p * φ p) :=
  ((regularizedKernel_contDiff hε).continuous.mul hφ).integrable_of_hasCompactSupport hc.mul_left

/-- The regularized distributional identity is proved from the actual
calculus and two integrations by parts, with no integrability premises. -/
theorem integral_regularizedLog_laplacian {ε : ℝ} (hε : 0 < ε) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ p, regularizedLog ε p * coordinateLaplacian φ p) =
      ∫ p, regularizedKernel ε p * φ p := by
  rw [integral_mul_coordinateLaplacian (regularizedLog ε) φ
    (regularizedLog_contDiff hε) hφ hc]
  simp_rw [coordinateLaplacian_regularizedLog hε]

end FlowAnalysis.RegularizedLogarithm
