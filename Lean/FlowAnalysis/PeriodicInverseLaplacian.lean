module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothFourierSynthesis

@[expose] public section

/-!
# The actual periodic inverse negative Laplacian on smooth scalar data

The zero frequency is set to zero. At every nonzero integer frequency the
inverse symbol is 1/(4*pi^2*|k|^2). The actual smooth solution is constructed
by the proved smooth Fourier synthesis theorem, and its Laplacian equation,
zero Haar mean, uniqueness and linearity follow from integral Fourier
identities for the original quotient functions.
-/

noncomputable section

namespace FlowAnalysis.PeriodicInverseLaplacian

open MeasureTheory FourierLeray TorusFourier TorusSmooth TorusDerivatives
open TorusLaplacian TorusSolenoidal SmoothFourierSynthesis
open scoped ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem squaredFrequency_ge_one (k : Frequency) (hk : k ≠ 0) :
    1 ≤ squaredFrequency k := by
  have hex : ∃ i, k i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hk (funext hn)
  obtain ⟨i, hi⟩ := hex
  have habs : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hsq : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := (one_le_sq_iff_one_le_abs _).mpr habs
  exact hsq.trans (Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i))

theorem stokesSymbol_ne_zero (k : Frequency) (hk : k ≠ 0) : stokesSymbol k ≠ 0 := by
  rw [stokesSymbol_eq]
  exact_mod_cast (show 4 * Real.pi ^ 2 * squaredFrequency k ≠ 0 by
    exact ne_of_gt (mul_pos (by positivity) (squaredFrequency_pos k hk)))

def inverseSymbol (k : Frequency) : ℂ := (stokesSymbol k)⁻¹

@[simp] theorem inverseSymbol_zero : inverseSymbol 0 = 0 := by
  simp [inverseSymbol]

theorem inverseSymbol_eq (k : Frequency) :
    inverseSymbol k = ((4 * Real.pi ^ 2 * squaredFrequency k)⁻¹ : ℝ) := by
  rw [inverseSymbol, stokesSymbol_eq, Complex.ofReal_inv]

theorem inverseSymbol_norm_le_one (k : Frequency) : ‖inverseSymbol k‖ ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk]
  have hs := squaredFrequency_ge_one k hk
  have hp : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hd : (1 : ℝ) ≤ 4 * Real.pi ^ 2 * squaredFrequency k := by nlinarith
  rw [inverseSymbol_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 4 * Real.pi ^ 2 * squaredFrequency k))]
  exact (inv_le_one₀ (lt_of_lt_of_le zero_lt_one hd)).mpr hd

def inverseCoefficients (f : SmoothScalar) (k : Frequency) : ℂ :=
  inverseSymbol k * UnitAddTorus.mFourierCoeff f.val k

theorem inverseCoefficients_rapid (f : SmoothScalar) : Rapid (inverseCoefficients f) :=
  (smooth_coefficients_rapid f).mul_bounded zero_le_one inverseSymbol_norm_le_one

/-- This is an actual C-infinity function on the quotient torus. -/
def inverseLaplacian (f : SmoothScalar) : SmoothScalar :=
  smoothSeries (inverseCoefficients f) (inverseCoefficients_rapid f)

theorem inverseLaplacian_fourier (f : SmoothScalar) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (inverseLaplacian f).val k =
      inverseSymbol k * UnitAddTorus.mFourierCoeff f.val k :=
  smoothSeries_fourier _ _ k

def scalarMean (f : SmoothScalar) : ℂ := ∫ q : Torus, f.val q

theorem scalarMean_eq_fourier_zero (f : SmoothScalar) :
    scalarMean f = UnitAddTorus.mFourierCoeff f.val 0 := by
  simp only [scalarMean, UnitAddTorus.mFourierCoeff, neg_zero,
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]

theorem inverseLaplacian_mean_zero (f : SmoothScalar) :
    scalarMean (inverseLaplacian f) = 0 := by
  rw [scalarMean_eq_fourier_zero, inverseLaplacian_fourier, inverseSymbol_zero, zero_mul]

def negativeLaplacianScalar (f : SmoothScalar) : SmoothScalar :=
  TorusSmooth.neg (TorusSmooth.add (derivativeWord f [0, 0]) (derivativeWord f [1, 1]))

theorem negativeLaplacianScalar_fourier (f : SmoothScalar) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (negativeLaplacianScalar f).val k =
      stokesSymbol k * UnitAddTorus.mFourierCoeff f.val k := by
  have h := congrArg (fun v : Coefficient => v 0)
    (negativeLaplacianSmooth_fourier (fun _ => f) k)
  simpa only [PiLp.smul_apply, smul_eq_mul, vectorL2_fourier_component,
    negativeLaplacianSmooth, negativeLaplacianScalar] using h

theorem negativeLaplacianScalar_mean_zero (f : SmoothScalar) :
    scalarMean (negativeLaplacianScalar f) = 0 := by
  rw [scalarMean_eq_fourier_zero, negativeLaplacianScalar_fourier, stokesSymbol_zero, zero_mul]

def constantScalar (c : ℂ) : SmoothScalar :=
  ⟨ContinuousMap.const Torus c, contDiff_const⟩

theorem constantScalar_fourier (c : ℂ) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (constantScalar c).val k = if k = 0 then c else 0 := by
  classical
  have he : (constantScalar c).val = c • UnitAddTorus.mFourier 0 := by
    ext q
    simp [constantScalar, UnitAddTorus.mFourier_zero]
  rw [he, ← coefficientCLM_apply, map_smul, coefficientCLM_character]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]

theorem smoothScalar_eq_of_fourier_eq (f g : SmoothScalar)
    (h : ∀ k, UnitAddTorus.mFourierCoeff f.val k = UnitAddTorus.mFourierCoeff g.val k) : f = g := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply continuous_eq_zero_of_fourier_zero
  intro k
  rw [mFourierCoeff_sub, h k, sub_self]

/-- The equation includes the required removal of the mean of arbitrary
smooth input. For zero-mean input the right side is exactly that input. -/
theorem negativeLaplacian_inverse (f : SmoothScalar) :
    negativeLaplacianScalar (inverseLaplacian f) =
      TorusSmooth.sub f (constantScalar (scalarMean f)) := by
  apply smoothScalar_eq_of_fourier_eq
  intro k
  rw [negativeLaplacianScalar_fourier, inverseLaplacian_fourier,
    TorusSmooth.sub_val, mFourierCoeff_sub, constantScalar_fourier]
  by_cases hk : k = 0
  · subst k
    simp [scalarMean_eq_fourier_zero]
  · simp only [ite_eq_right hk, sub_zero, inverseSymbol]
    rw [← mul_assoc, mul_inv_cancel₀ (stokesSymbol_ne_zero k hk), one_mul]

theorem inverse_negativeLaplacian (f : SmoothScalar) :
    inverseLaplacian (negativeLaplacianScalar f) =
      TorusSmooth.sub f (constantScalar (scalarMean f)) := by
  apply smoothScalar_eq_of_fourier_eq
  intro k
  rw [inverseLaplacian_fourier, negativeLaplacianScalar_fourier,
    TorusSmooth.sub_val, mFourierCoeff_sub, constantScalar_fourier]
  by_cases hk : k = 0
  · subst k
    simp [scalarMean_eq_fourier_zero]
  · simp only [ite_eq_right hk, sub_zero, inverseSymbol]
    rw [← mul_assoc, inv_mul_cancel₀ (stokesSymbol_ne_zero k hk), one_mul]

theorem negativeLaplacian_inverse_of_mean_zero (f : SmoothScalar) (hf : scalarMean f = 0) :
    negativeLaplacianScalar (inverseLaplacian f) = f := by
  rw [negativeLaplacian_inverse, hf]
  apply Subtype.ext
  ext q
  simp [constantScalar]

theorem inverseLaplacian_add (f g : SmoothScalar) :
    inverseLaplacian (TorusSmooth.add f g) =
      TorusSmooth.add (inverseLaplacian f) (inverseLaplacian g) := by
  apply smoothScalar_eq_of_fourier_eq
  intro k
  simp only [inverseLaplacian_fourier, TorusSmooth.add_val, mFourierCoeff_add]
  ring

theorem inverseLaplacian_smul (c : ℂ) (f : SmoothScalar) :
    inverseLaplacian (TorusSmooth.smul c f) = TorusSmooth.smul c (inverseLaplacian f) := by
  apply smoothScalar_eq_of_fourier_eq
  intro k
  simp only [inverseLaplacian_fourier, TorusSmooth.smul_val, mFourierCoeff_smul]
  ring

theorem inverseLaplacian_derivative (f : SmoothScalar) (j : Fin 2) :
    inverseLaplacian (derivative f j) = derivative (inverseLaplacian f) j := by
  apply smoothScalar_eq_of_fourier_eq
  intro k
  rw [inverseLaplacian_fourier, mFourierCoeff_derivative, mFourierCoeff_derivative,
    inverseLaplacian_fourier]
  ring

/-- A smooth scalar with zero mean is uniquely determined by its negative
Laplacian. This is uniqueness of actual continuous quotient functions. -/
theorem negativeLaplacian_injective_on_mean_zero (f g : SmoothScalar)
    (hf : scalarMean f = 0) (hg : scalarMean g = 0)
    (heq : negativeLaplacianScalar f = negativeLaplacianScalar g) : f = g := by
  apply smoothScalar_eq_of_fourier_eq
  intro k
  by_cases hk : k = 0
  · subst k
    rw [← scalarMean_eq_fourier_zero, ← scalarMean_eq_fourier_zero, hf, hg]
  · have h := congrArg (fun u : SmoothScalar => UnitAddTorus.mFourierCoeff u.val k) heq
    rw [negativeLaplacianScalar_fourier, negativeLaplacianScalar_fourier] at h
    exact mul_left_cancel₀ (stokesSymbol_ne_zero k hk) h

end FlowAnalysis.PeriodicInverseLaplacian
