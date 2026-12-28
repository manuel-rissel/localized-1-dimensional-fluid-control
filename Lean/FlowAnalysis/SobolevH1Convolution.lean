module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevProduct
public import FlowAnalysis.SobolevScale

@[expose] public section

/-!
# A weighted convolution estimate at H1 in two dimensions

The inverse H2 weight already proved square summable controls the convolution
of two inverse H1 weights.  Cauchy--Schwarz at each output frequency, followed
by an actual summable reindexing of the two frequency variables, gives the
H1 by H1 to L2 product estimate at the sequence level.  The coefficient
sequences are arbitrary actual square-summable sequences; no analytic
embedding or product bound is an input.
-/

noncomputable section

namespace FlowAnalysis.SobolevH1Convolution

open FourierLeray FourierTranspose SobolevProduct SobolevScale
open scoped ENNReal

abbrev RealSequence := lp (fun _ : Frequency => ℝ) 2

def frequencyFlip (k : Frequency) : Frequency ≃ Frequency where
  toFun l := k - l
  invFun l := k - l
  left_inv l := by ext i; simp only [Pi.sub_apply]; omega
  right_inv l := by ext i; simp only [Pi.sub_apply]; omega

def shifted (k : Frequency) (a : RealSequence) : RealSequence :=
  ⟨fun l => a (k - l), by
    apply memℓp_gen
    simpa [frequencyFlip, Function.comp_def] using
      (frequencyFlip k).summable_iff.mpr (square_summable a)⟩

theorem norm_shifted (k : Frequency) (a : RealSequence) : ‖shifted k a‖ = ‖a‖ := by
  have hs : ‖shifted k a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact (frequencyFlip k).tsum_eq (fun l => ‖a l‖ ^ 2)
  nlinarith [norm_nonneg (shifted k a), norm_nonneg a]

theorem sobolevWeight_one_sq (k : Frequency) :
    sobolevWeight 1 k ^ 2 = 1 + squaredFrequency k := by
  have hp : 0 ≤ 1 + squaredFrequency k := (one_le_frequencyBase k).trans' zero_le_one
  rw [sobolevWeight, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt hp

theorem inverse_one_weight_sq (k : Frequency) :
    (sobolevWeight 1 k)⁻¹ ^ 2 = inverseH2Weight k := by
  rw [inv_pow, sobolevWeight_one_sq]
  rfl

theorem inverse_pair_summable (k : Frequency) :
    Summable (fun l => inverseH2Weight l * inverseH2Weight (k - l)) := by
  have hs := lp.summable_mul
    (show (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal by
      simpa using Real.HolderConjugate.two_two)
    inverseH2Sequence (shifted k inverseH2Sequence)
  simpa only [inverseH2Sequence, shifted, Real.norm_eq_abs,
    abs_of_pos (inverseH2Weight_pos _)] using hs

theorem inverse_pair_tsum_le (k : Frequency) :
    (∑' l, inverseH2Weight l * inverseH2Weight (k - l)) ≤ embeddingConstant ^ 2 := by
  have hs := lp.tsum_mul_le_mul_norm'
    (show (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal by
      simpa using Real.HolderConjugate.two_two)
    inverseH2Sequence (shifted k inverseH2Sequence)
  rw [norm_shifted] at hs
  simpa only [inverseH2Sequence, shifted, Real.norm_eq_abs,
    abs_of_pos (inverseH2Weight_pos _), embeddingConstant, pow_two] using hs

def inversePair (k : Frequency) : RealSequence :=
  ⟨fun l => (sobolevWeight 1 l)⁻¹ * (sobolevWeight 1 (k - l))⁻¹, by
    apply memℓp_gen
    simpa [Real.norm_eq_abs, sq_abs, mul_pow, sobolevWeight_one_sq, inverseH2Weight] using
      inverse_pair_summable k⟩

theorem norm_inversePair_le (k : Frequency) : ‖inversePair k‖ ≤ embeddingConstant := by
  apply (sq_le_sq₀ (norm_nonneg _) embeddingConstant_nonneg).mp
  rw [norm_sq_eq_tsum]
  simpa only [inversePair, Real.norm_eq_abs, sq_abs, mul_pow, inverse_one_weight_sq] using
    inverse_pair_tsum_le k

theorem product_pair_sq_summable (a b : RealSequence) (k : Frequency) :
    Summable (fun l => ‖a l‖ ^ 2 * ‖b (k - l)‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun l => by positivity)
    (fun l => ?_) ((square_summable a).mul_right (‖b‖ ^ 2))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) b (k - l)) 2)
    (sq_nonneg _)

def productPair (a b : RealSequence) (k : Frequency) : RealSequence :=
  ⟨fun l => ‖a l‖ * ‖b (k - l)‖, by
    apply memℓp_gen
    simpa [norm_mul, norm_norm, mul_pow] using product_pair_sq_summable a b k⟩

def pairEnergy (a b : RealSequence) (k : Frequency) : ℝ :=
  ∑' l, ‖a l‖ ^ 2 * ‖b (k - l)‖ ^ 2

theorem norm_productPair_sq (a b : RealSequence) (k : Frequency) :
    ‖productPair a b k‖ ^ 2 = pairEnergy a b k := by
  rw [norm_sq_eq_tsum]
  simp only [productPair, pairEnergy, norm_mul, norm_norm, mul_pow]

theorem pairEnergy_nonneg (a b : RealSequence) (k : Frequency) : 0 ≤ pairEnergy a b k :=
  tsum_nonneg (fun _l => mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The exact bijection from output/input indices to the two input indices. -/
def sumIndex : Frequency × Frequency ≃ Frequency × Frequency where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by
    apply Prod.ext
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    · rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      omega

theorem double_energy_summable (a b : RealSequence) :
    Summable (fun p : Frequency × Frequency => ‖a p.2‖ ^ 2 * ‖b (p.1 - p.2)‖ ^ 2) := by
  have hs := (square_summable a).mul_of_nonneg (square_summable b)
    (fun l => sq_nonneg ‖a l‖) (fun l => sq_nonneg ‖b l‖)
  exact sumIndex.summable_iff.mpr hs

theorem pairEnergy_summable (a b : RealSequence) : Summable (pairEnergy a b) :=
  (double_energy_summable a b).prod

theorem pairEnergy_tsum (a b : RealSequence) :
    (∑' k, pairEnergy a b k) = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  have hs := (square_summable a).mul_of_nonneg (square_summable b)
    (fun l => sq_nonneg ‖a l‖) (fun l => sq_nonneg ‖b l‖)
  calc
    _ = ∑' p : Frequency × Frequency, ‖a p.2‖ ^ 2 * ‖b (p.1 - p.2)‖ ^ 2 :=
      (double_energy_summable a b).tsum_prod.symm
    _ = ∑' p : Frequency × Frequency, ‖a p.1‖ ^ 2 * ‖b p.2‖ ^ 2 :=
      sumIndex.tsum_eq (fun p => ‖a p.1‖ ^ 2 * ‖b p.2‖ ^ 2)
    _ = (∑' l, ‖a l‖ ^ 2) * ∑' l, ‖b l‖ ^ 2 :=
      ((square_summable a).tsum_mul_tsum (square_summable b) hs).symm
    _ = _ := by rw [← norm_sq_eq_tsum, ← norm_sq_eq_tsum]

/-- The weighted Cauchy--Schwarz bound for one actual vector-valued
convolution coefficient.  Its only pointwise input identifies the term
with its weighted coefficient majorant. -/
theorem convolution_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    (a b : RealSequence) (k : Frequency) (F : Frequency → E)
    (hF : ∀ l, ‖F l‖ ≤ ‖productPair a b k l‖ * ‖inversePair k l‖) :
    ‖∑' l, F l‖ ^ 2 ≤ embeddingConstant ^ 2 * pairEnergy a b k := by
  have hs := lp.summable_mul
    (show (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal by
      simpa using Real.HolderConjugate.two_two)
    (productPair a b k) (inversePair k)
  have hnorm : Summable (fun l => ‖F l‖) :=
    Summable.of_nonneg_of_le (fun l => norm_nonneg _) hF hs
  have hb : ‖∑' l, F l‖ ≤ ‖productPair a b k‖ * embeddingConstant := by
    calc
      _ ≤ ∑' l, ‖F l‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' l, ‖productPair a b k l‖ * ‖inversePair k l‖ :=
        hnorm.tsum_le_tsum hF hs
      _ ≤ ‖productPair a b k‖ * ‖inversePair k‖ :=
        lp.tsum_mul_le_mul_norm'
          (show (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal by
            simpa using Real.HolderConjugate.two_two)
          (productPair a b k) (inversePair k)
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_inversePair_le k) (norm_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, norm_productPair_sq] at hsq
  simpa only [mul_comm] using hsq

end FlowAnalysis.SobolevH1Convolution
