module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalQuadratic
public import FlowAnalysis.SobolevBochner
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# Concrete Fourier summability and uniform bounds in two dimensions

The inverse H² weight is proved square summable on the genuine frequency
lattice. Cauchy--Schwarz then gives absolute summability of the actual
integral Fourier coefficients, and Mathlib's Fourier reconstruction theorem
gives a uniform bound for the original smooth quotient fields.
-/

noncomputable section

namespace FlowAnalysis.SobolevProduct

open MeasureTheory FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev
open SobolevLens CoreTransportSobolev PhysicalQuadratic
open scoped ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem summable_inverse_one_add_int_sq :
    Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) := by
  have hn : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
  have hz : Summable (fun n : ℤ => ((|(n : ℝ)| + 1) ^ 2)⁻¹) := by
    apply Summable.of_nat_of_neg
    · simpa only [Int.cast_natCast, Nat.abs_cast] using hn
    · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using hn
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hz.mul_left 2)
  calc
    (1 + (n : ℝ) ^ 2)⁻¹ = 1 / (1 + (n : ℝ) ^ 2) := by rw [one_div]
    _ ≤ 2 / (|(n : ℝ)| + 1) ^ 2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [sq_abs (n : ℝ), sq_nonneg (|(n : ℝ)| - 1)]
    _ = _ := div_eq_mul_inv _ _

/-- The actual inverse H² weight on the two-dimensional frequency lattice. -/
def inverseH2Weight (k : Frequency) : ℝ := (1 + squaredFrequency k)⁻¹

theorem inverseH2Weight_pos (k : Frequency) : 0 < inverseH2Weight k := by
  unfold inverseH2Weight
  rw [squaredFrequency_coordinates]
  positivity

theorem inverseH2Weight_sq_summable : Summable (fun k => inverseH2Weight k ^ 2) := by
  have hp := summable_inverse_one_add_int_sq.mul_of_nonneg
    summable_inverse_one_add_int_sq (fun n => by positivity) (fun n => by positivity)
  have hf : Summable (fun k : Frequency =>
      (1 + (k 0 : ℝ) ^ 2)⁻¹ * (1 + (k 1 : ℝ) ^ 2)⁻¹) :=
    (finTwoArrowEquiv ℤ).summable_iff.mpr hp
  apply Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) hf
  unfold inverseH2Weight
  rw [squaredFrequency_coordinates, inv_pow, ← mul_inv]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ),
    sq_nonneg ((k 0 : ℝ) ^ 2), sq_nonneg ((k 1 : ℝ) ^ 2),
    mul_nonneg (sq_nonneg (k 0 : ℝ)) (sq_nonneg (k 1 : ℝ))]

def inverseH2Sequence : lp (fun _ : Frequency => ℝ) 2 :=
  ⟨inverseH2Weight, by
    apply memℓp_gen
    simpa [Real.norm_eq_abs, abs_of_pos (inverseH2Weight_pos _)] using
      inverseH2Weight_sq_summable⟩

/-- A finite universal embedding constant, defined from a proved ℓ² element. -/
def embeddingConstant : ℝ := ‖inverseH2Sequence‖

theorem embeddingConstant_nonneg : 0 ≤ embeddingConstant := norm_nonneg _

def normSequence {E : Frequency → Type*} [∀ k, NormedAddCommGroup (E k)]
    (u : lp E 2) : lp (fun _ : Frequency => ℝ) 2 :=
  ⟨fun k => ‖u k‖, by
    apply memℓp_gen
    simpa using FourierTranspose.square_summable u⟩

theorem norm_normSequence {E : Frequency → Type*} [∀ k, NormedAddCommGroup (E k)]
    (u : lp E 2) : ‖normSequence u‖ = ‖u‖ := by
  have h : ‖normSequence u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [FourierTranspose.norm_sq_eq_tsum, FourierTranspose.norm_sq_eq_tsum]
    simp only [normSequence, norm_norm]
  nlinarith [norm_nonneg (normSequence u), norm_nonneg u]

theorem sobolevWeight_two (k : Frequency) : sobolevWeight 2 k = 1 + squaredFrequency k := by
  norm_num [sobolevWeight]

theorem weighted_norm_mul_inverseH2 (u : Sobolev 2) (k : Frequency) :
    ‖normSequence (weighted 2 u) k‖ * ‖inverseH2Sequence k‖ = ‖fourier u.val k‖ := by
  change ‖‖weighted 2 u k‖‖ * ‖inverseH2Weight k‖ = _
  rw [norm_norm, Real.norm_eq_abs, abs_of_pos (inverseH2Weight_pos k),
    weighted_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sobolevWeight_pos 2 k), sobolevWeight_two]
  unfold inverseH2Weight
  have hpos : 0 < 1 + squaredFrequency k := by
    rw [squaredFrequency_coordinates]
    positivity
  field_simp

/-- Absolute summability of the genuine Fourier coefficients of every H²
state, with no smoothness or convergence premise. -/
theorem fourier_norm_summable (u : Sobolev 2) : Summable (fun k => ‖fourier u.val k‖) := by
  have h := lp.summable_mul
    (show (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal by
      simpa using Real.HolderConjugate.two_two)
    (normSequence (weighted 2 u)) inverseH2Sequence
  simpa only [weighted_norm_mul_inverseH2] using h

theorem fourier_norm_tsum_le (u : Sobolev 2) :
    (∑' k, ‖fourier u.val k‖) ≤ embeddingConstant * ‖u‖ := by
  have h := lp.tsum_mul_le_mul_norm'
    (show (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal by
      simpa using Real.HolderConjugate.two_two)
    (normSequence (weighted 2 u)) inverseH2Sequence
  rw [embeddingConstant, mul_comm]
  simpa only [weighted_norm_mul_inverseH2, norm_normSequence, ← norm_eq_weighted] using h

theorem smooth_component_fourier_norm_summable (u : SmoothVector) (j : Fin 2) :
    Summable (fun k => ‖UnitAddTorus.mFourierCoeff (u j).val k‖) := by
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _)
    (fun k => ?_) (fourier_norm_summable (ofSmoothVector 2 u))
  rw [← vectorL2_fourier_component]
  exact PiLp.norm_apply_le (fourier (vectorL2 u) k) j

/-- Fourier reconstruction bounds the uniform norm of each original
continuous component by the actual H² norm of the vector field. -/
theorem smooth_component_uniform_norm_le (u : SmoothVector) (j : Fin 2) :
    ‖(u j).val‖ ≤ embeddingConstant * ‖ofSmoothVector 2 u‖ := by
  have hs := smooth_component_fourier_norm_summable u j
  have hr := UnitAddTorus.hasSum_mFourier_series_of_summable hs.of_norm
  calc
    ‖(u j).val‖ = ‖∑' k, UnitAddTorus.mFourierCoeff (u j).val k •
        UnitAddTorus.mFourier k‖ := congrArg norm hr.tsum_eq.symm
    _ ≤ ∑' k, ‖UnitAddTorus.mFourierCoeff (u j).val k • UnitAddTorus.mFourier k‖ :=
      norm_tsum_le_tsum_norm (by simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using hs)
    _ = ∑' k, ‖UnitAddTorus.mFourierCoeff (u j).val k‖ := by
      simp only [norm_smul, UnitAddTorus.mFourier_norm, mul_one]
    _ ≤ ∑' k, ‖fourier (ofSmoothVector 2 u).val k‖ := by
      apply Summable.tsum_le_tsum (fun k => ?_) hs (fourier_norm_summable (ofSmoothVector 2 u))
      rw [← vectorL2_fourier_component]
      exact PiLp.norm_apply_le (fourier (vectorL2 u) k) j
    _ ≤ _ := fourier_norm_tsum_le (ofSmoothVector 2 u)

theorem smooth_component_norm_le (u : SmoothVector) (j : Fin 2) (q : Torus) :
    ‖(u j).val q‖ ≤ embeddingConstant * ‖ofSmoothVector 2 u‖ :=
  ((u j).val.norm_coe_le_norm q).trans (smooth_component_uniform_norm_le u j)

/-- Genuine pointwise multiplication of one velocity component with a
smooth vector field. The multiplication precedes every norm estimate. -/
def componentProduct (u v : SmoothVector) (j : Fin 2) : SmoothVector :=
  fun i => ⟨(u j).val * (v i).val, (u j).property.mul (v i).property⟩

theorem vectorContinuous_componentProduct (u v : SmoothVector) (j : Fin 2) (q : Torus) :
    vectorContinuous (componentProduct u v j) q = (u j).val q • vectorContinuous v q := by
  apply PiLp.ext
  intro i
  rfl

theorem componentProduct_L2_norm_le (u v : SmoothVector) (j : Fin 2) :
    ‖vectorL2 (componentProduct u v j)‖ ≤
      embeddingConstant * ‖ofSmoothVector 2 u‖ * ‖vectorL2 v‖ := by
  let C := embeddingConstant * ‖ofSmoothVector 2 u‖
  have hC : 0 ≤ C := mul_nonneg embeddingConstant_nonneg (norm_nonneg _)
  have hint (w : SmoothVector) : Integrable (fun q : Torus => ‖vectorContinuous w q‖ ^ 2) :=
    ((vectorContinuous w).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : ‖vectorL2 (componentProduct u v j)‖ ^ 2 ≤ C ^ 2 * ‖vectorL2 v‖ ^ 2 := by
    rw [vectorL2, ofContinuous_norm_sq, vectorL2, ofContinuous_norm_sq,
      ← integral_const_mul]
    apply integral_mono (hint _) ((hint v).const_mul (C ^ 2))
    intro q
    change ‖vectorContinuous (componentProduct u v j) q‖ ^ 2 ≤ C ^ 2 * ‖vectorContinuous v q‖ ^ 2
    rw [vectorContinuous_componentProduct, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (smooth_component_norm_le u j q) 2) (sq_nonneg _)
  change _ ≤ C * ‖vectorL2 v‖
  nlinarith [norm_nonneg (vectorL2 (componentProduct u v j)), norm_nonneg (vectorL2 v),
    mul_nonneg hC (norm_nonneg (vectorL2 v))]

/-- Actual Leibniz rule in the independently constructed smooth quotient
representation. No Fourier convolution identity is assumed. -/
theorem coordinateDerivative_componentProduct (u v : SmoothVector) (i j : Fin 2) :
    vectorDerivativeWord (componentProduct u v j) [i] =
      vectorAdd (componentProduct (vectorDerivativeWord u [i]) v j)
        (componentProduct u (vectorDerivativeWord v [i]) j) := by
  funext k
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  change fderiv ℝ (fun x => pullback (u j).val x * pullback (v k).val x) p
      (DistributionAffine2D.coordinateDirection i) =
    fderiv ℝ (pullback (u j).val) p (DistributionAffine2D.coordinateDirection i) *
      pullback (v k).val p +
    pullback (u j).val p *
      fderiv ℝ (pullback (v k).val) p (DistributionAffine2D.coordinateDirection i)
  rw [fderiv_fun_mul ((u j).property.differentiable (by simp) p)
    ((v k).property.differentiable (by simp) p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem vectorDerivativeWord_add (u v : SmoothVector) (js : List (Fin 2)) :
    vectorDerivativeWord (vectorAdd u v) js =
      vectorAdd (vectorDerivativeWord u js) (vectorDerivativeWord v js) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  change pullback (derivativeWord (TorusSmooth.add (u i) (v i)) js).val p =
    pullback (derivativeWord (u i) js).val p + pullback (derivativeWord (v i) js).val p
  rw [derivativeWord_pullback, derivativeWord_pullback, derivativeWord_pullback]
  exact congrFun (PhysicalStress.directionalWord_add (u i).property (v i).property
    (js.map DistributionAffine2D.coordinateDirection)) p

theorem vectorDerivativeWord_cons (u : SmoothVector) (j : Fin 2) (js : List (Fin 2)) :
    vectorDerivativeWord u (j :: js) = vectorDerivativeWord (vectorDerivativeWord u [j]) js := rfl

theorem smooth_vector_norm_le (u : SmoothVector) (q : Torus) :
    ‖vectorContinuous u q‖ ≤ 2 * embeddingConstant * ‖ofSmoothVector 2 u‖ := by
  let C := embeddingConstant * ‖ofSmoothVector 2 u‖
  have hC : 0 ≤ C := mul_nonneg embeddingConstant_nonneg (norm_nonneg _)
  have h₀ : ‖(u 0).val q‖ ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (smooth_component_norm_le u 0 q) 2
  have h₁ : ‖(u 1).val q‖ ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (smooth_component_norm_le u 1 q) 2
  have hs : ‖vectorContinuous u q‖ ^ 2 = ‖(u 0).val q‖ ^ 2 + ‖(u 1).val q‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rfl
  change _ ≤ 2 * embeddingConstant * ‖ofSmoothVector 2 u‖
  have heq : 2 * embeddingConstant * ‖ofSmoothVector 2 u‖ = 2 * C := by dsimp [C]; ring
  rw [heq]
  nlinarith [norm_nonneg (vectorContinuous u q)]

/-- Pointwise domination implies domination in the genuine vector L² norm. -/
theorem vectorL2_norm_le_of_pointwise (u v : SmoothVector) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ q : Torus, ‖vectorContinuous u q‖ ≤ C * ‖vectorContinuous v q‖) :
    ‖vectorL2 u‖ ≤ C * ‖vectorL2 v‖ := by
  have hint (w : SmoothVector) : Integrable (fun q : Torus => ‖vectorContinuous w q‖ ^ 2) :=
    ((vectorContinuous w).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : ‖vectorL2 u‖ ^ 2 ≤ C ^ 2 * ‖vectorL2 v‖ ^ 2 := by
    rw [vectorL2, ofContinuous_norm_sq, vectorL2, ofContinuous_norm_sq, ← integral_const_mul]
    apply integral_mono (hint u) ((hint v).const_mul (C ^ 2))
    intro q
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h q) 2
  nlinarith [norm_nonneg (vectorL2 u), norm_nonneg (vectorL2 v),
    mul_nonneg hC (norm_nonneg (vectorL2 v))]

/-- The symmetric L² product estimate puts the uniform norm on the vector
factor; the factor two comes only from bounding its two components. -/
theorem componentProduct_L2_norm_le_swap (u v : SmoothVector) (j : Fin 2) :
    ‖vectorL2 (componentProduct u v j)‖ ≤
      2 * embeddingConstant * ‖ofSmoothVector 2 v‖ * ‖vectorL2 u‖ := by
  apply vectorL2_norm_le_of_pointwise _ u
    (mul_nonneg (mul_nonneg (by norm_num) embeddingConstant_nonneg) (norm_nonneg _))
  intro q
  rw [vectorContinuous_componentProduct, norm_smul, mul_comm]
  exact mul_le_mul (smooth_vector_norm_le v q)
    (PiLp.norm_apply_le (vectorContinuous u q) j) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) embeddingConstant_nonneg) (norm_nonneg _))

end FlowAnalysis.SobolevProduct
