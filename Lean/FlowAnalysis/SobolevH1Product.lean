module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevH1Convolution
public import FlowAnalysis.SmoothProductFourier

@[expose] public section

/-!
# Actual H1 by H1 to L2 multiplication on the two-dimensional torus

The product is the independently defined pointwise product of actual smooth
quotient fields.  Its genuine integral Fourier coefficients satisfy the
proved convolution formula.  The weighted sequence estimate and Parseval
then give a same-H1-input product bound.  No L4 embedding or product estimate
is assumed.  The harmless factor two covers the two output components.
-/

noncomputable section

namespace FlowAnalysis.SobolevH1Product

open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev
open SobolevProduct SobolevH1Convolution
open scoped ENNReal

def h1NormSequence (u : SmoothVector) : RealSequence :=
  normSequence (weighted ((1 : ℕ) : ℝ) (ofSmoothVector 1 u))

theorem norm_h1NormSequence (u : SmoothVector) :
    ‖h1NormSequence u‖ = ‖ofSmoothVector 1 u‖ :=
  norm_normSequence (weighted ((1 : ℕ) : ℝ) (ofSmoothVector 1 u))

theorem h1NormSequence_norm_apply (u : SmoothVector) (k : Frequency) :
    ‖h1NormSequence u k‖ = sobolevWeight 1 k * ‖fourier (vectorL2 u) k‖ := by
  change ‖‖weighted ((1 : ℕ) : ℝ) (ofSmoothVector 1 u) k‖‖ = _
  rw [norm_norm, weighted_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sobolevWeight_pos ((1 : ℕ) : ℝ) k)]
  simp only [Nat.cast_one, ofSmoothVector_underlying]

theorem convolution_term_bound (u v : SmoothVector) (i j : Fin 2) (k l : Frequency) :
    ‖fourier (vectorL2 u) l j * fourier (vectorL2 v) (k - l) i‖ ≤
      ‖productPair (h1NormSequence u) (h1NormSequence v) k l‖ * ‖inversePair k l‖ := by
  have he : ‖productPair (h1NormSequence u) (h1NormSequence v) k l‖ *
      ‖inversePair k l‖ = ‖fourier (vectorL2 u) l‖ * ‖fourier (vectorL2 v) (k - l)‖ := by
    change ‖‖h1NormSequence u l‖ * ‖h1NormSequence v (k - l)‖‖ *
      ‖(sobolevWeight 1 l)⁻¹ * (sobolevWeight 1 (k - l))⁻¹‖ = _
    rw [norm_mul, norm_norm, norm_norm, h1NormSequence_norm_apply,
      h1NormSequence_norm_apply, norm_mul, norm_inv, norm_inv]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (sobolevWeight_pos 1 l), abs_of_pos (sobolevWeight_pos 1 (k - l))]
    field_simp [(sobolevWeight_pos 1 l).ne', (sobolevWeight_pos 1 (k - l)).ne']
  rw [he, norm_mul]
  exact mul_le_mul (PiLp.norm_apply_le (fourier (vectorL2 u) l) j)
    (PiLp.norm_apply_le (fourier (vectorL2 v) (k - l)) i) (norm_nonneg _) (norm_nonneg _)

/-- Actual product Fourier coefficients, after integrating on the genuine
quotient torus, obey the weighted convolution estimate. -/
theorem component_fourier_sq_le (u v : SmoothVector) (i j : Fin 2) (k : Frequency) :
    ‖fourier (vectorL2 (componentProduct u v j)) k i‖ ^ 2 ≤
      embeddingConstant ^ 2 * pairEnergy (h1NormSequence u) (h1NormSequence v) k := by
  have he : fourier (vectorL2 (componentProduct u v j)) k i =
      ∑' l, fourier (vectorL2 u) l j * fourier (vectorL2 v) (k - l) i := by
    simpa only [vectorL2_fourier_component, componentProduct] using
      SmoothProductFourier.product_fourier (u j) (v i) k
  rw [he]
  exact convolution_norm_sq_le (h1NormSequence u) (h1NormSequence v) k _
    (fun l => convolution_term_bound u v i j k l)

theorem vector_fourier_sq_le (u v : SmoothVector) (j : Fin 2) (k : Frequency) :
    ‖fourier (vectorL2 (componentProduct u v j)) k‖ ^ 2 ≤
      (2 * embeddingConstant ^ 2) * pairEnergy (h1NormSequence u) (h1NormSequence v) k := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have h₀ := component_fourier_sq_le u v 0 j k
  have h₁ := component_fourier_sq_le u v 1 j k
  linarith

def productConstant : ℝ := 2 * embeddingConstant

theorem productConstant_nonneg : 0 ≤ productConstant :=
  mul_nonneg (by norm_num) embeddingConstant_nonneg

/-- The exact input orders are H1 and H1.  The conclusion concerns the
literal L2 norm of the actual physical component-vector product. -/
theorem componentProduct_L2_norm_le (u v : SmoothVector) (j : Fin 2) :
    ‖vectorL2 (componentProduct u v j)‖ ≤
      productConstant * ‖ofSmoothVector 1 u‖ * ‖ofSmoothVector 1 v‖ := by
  have hs := FourierTranspose.square_summable (fourier (vectorL2 (componentProduct u v j)))
  have hb : ‖vectorL2 (componentProduct u v j)‖ ^ 2 ≤
      (2 * embeddingConstant ^ 2) *
        (‖h1NormSequence u‖ ^ 2 * ‖h1NormSequence v‖ ^ 2) := by
    calc
      _ = ∑' k, ‖fourier (vectorL2 (componentProduct u v j)) k‖ ^ 2 := parseval _
      _ ≤ ∑' k, (2 * embeddingConstant ^ 2) *
          pairEnergy (h1NormSequence u) (h1NormSequence v) k :=
        hs.tsum_le_tsum (fun k => vector_fourier_sq_le u v j k)
          ((pairEnergy_summable (h1NormSequence u) (h1NormSequence v)).mul_left _)
      _ = _ := by rw [tsum_mul_left, pairEnergy_tsum]
  rw [norm_h1NormSequence, norm_h1NormSequence] at hb
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (mul_nonneg productConstant_nonneg (norm_nonneg _)) (norm_nonneg _))).mp
  unfold productConstant
  nlinarith [mul_nonneg (sq_nonneg embeddingConstant)
    (mul_nonneg (sq_nonneg ‖ofSmoothVector 1 u‖) (sq_nonneg ‖ofSmoothVector 1 v‖))]

end FlowAnalysis.SobolevH1Product
