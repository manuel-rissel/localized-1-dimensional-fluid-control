module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusSolenoidal

@[expose] public section

/-!
# The actual negative Laplacian on smooth quotient fields

The operator is constructed from the two genuine second coordinate
derivatives. Its Fourier symbol is then proved to be the unit-period
factor `4*pi^2*|k|^2`. Actual smooth Fourier uniqueness yields the converse
from Fourier solenoidality to physical zero divergence. Consequently this
negative Laplacian preserves physical solenoidality, lies in the range of
the actual Leray projector, and has zero genuine Haar mean.

These are statements on the smooth domain embedded in H^m. No bounded
negative Laplacian H^m -> H^m is asserted.
-/

noncomputable section

namespace FlowAnalysis.TorusLaplacian

open Set MeasureTheory FourierLeray TorusFourier TorusSmooth TorusDerivatives
open TorusSolenoidal SmoothSobolev TorusSobolev

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Genuine continuous Fourier uniqueness. With zero coefficients the
Fourier series is summable, so its proved sum is both the field and zero. -/
theorem continuous_eq_zero_of_fourier_zero (f : C(Torus, ℂ))
    (hf : ∀ k : Frequency, UnitAddTorus.mFourierCoeff f k = 0) : f = 0 := by
  have hs : Summable (UnitAddTorus.mFourierCoeff f) := by
    have he : UnitAddTorus.mFourierCoeff f = fun _ => 0 := funext hf
    rw [he]
    exact summable_zero
  have hsum := UnitAddTorus.hasSum_mFourier_series_of_summable hs
  simp only [hf, zero_smul] at hsum
  exact hsum.unique hasSum_zero

/-- For an actual smooth field, the genuine Fourier divergence constraint
implies physical pointwise zero divergence of its planar pullback. -/
theorem hasZeroDivergence_of_frequencyDivergence_zero (u : SmoothVector)
    (hu : ∀ k, frequencyDivergence k (fourier (vectorL2 u) k) = 0) :
    HasZeroDivergence u := by
  have hd : (divergenceScalar u).val = 0 := by
    apply continuous_eq_zero_of_fourier_zero
    intro k
    rw [divergenceScalar_fourier, hu, mul_zero]
  intro p
  change pullback (divergenceScalar u).val p = 0
  rw [hd]
  rfl

theorem hasZeroDivergence_iff_frequencyDivergence_zero (u : SmoothVector) :
    HasZeroDivergence u ↔ ∀ k, frequencyDivergence k (fourier (vectorL2 u) k) = 0 :=
  ⟨frequencyDivergence_eq_zero u, hasZeroDivergence_of_frequencyDivergence_zero u⟩

/-- The converse also makes physical solenoidality of constant directional
derivatives a conclusion, rather than only a Fourier constraint. -/
theorem vectorDirectional_hasZeroDivergence (u : SmoothVector)
    (hu : HasZeroDivergence u) (d : Plane) : HasZeroDivergence (vectorDirectional u d) :=
  hasZeroDivergence_of_frequencyDivergence_zero _ (vectorDirectional_frequencyDivergence u hu d)

/-- The actual negative Laplacian, formed before any Fourier calculation. -/
def negativeLaplacianSmooth (u : SmoothVector) : SmoothVector :=
  fun i => TorusSmooth.neg (TorusSmooth.add
    (derivativeWord (u i) [0, 0]) (derivativeWord (u i) [1, 1]))

/-- The physical pullback is minus the sum of the two actual second
coordinate derivatives. The vectors are literal planar coordinate vectors. -/
theorem negativeLaplacianSmooth_pullback (u : SmoothVector) (i : Fin 2) (p : Plane) :
    pullback (negativeLaplacianSmooth u i).val p =
      -(Concentration.directionalWord [(1, 0), (1, 0)] (pullback (u i).val) p +
        Concentration.directionalWord [(0, 1), (0, 1)] (pullback (u i).val) p) := rfl

def stokesSymbol (k : Frequency) : ℂ := -(symbol k 0) ^ 2 - (symbol k 1) ^ 2

@[simp] theorem stokesSymbol_zero : stokesSymbol 0 = 0 := by simp [stokesSymbol]

theorem stokesSymbol_eq (k : Frequency) :
    stokesSymbol k = ((4 * Real.pi ^ 2 * squaredFrequency k : ℝ) : ℂ) := by
  rw [squaredFrequency_coordinates]
  unfold stokesSymbol symbol
  simp only [mul_pow, Complex.I_sq]
  push_cast
  ring

theorem stokesSymbol_re_nonneg (k : Frequency) : 0 ≤ (stokesSymbol k).re := by
  rw [stokesSymbol_eq, Complex.ofReal_re]
  unfold squaredFrequency
  positivity

theorem stokesSymbol_im_eq_zero (k : Frequency) : (stokesSymbol k).im = 0 := by
  rw [stokesSymbol_eq, Complex.ofReal_im]

theorem mFourierCoeff_neg (f : C(Torus, ℂ)) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (-f) k = -UnitAddTorus.mFourierCoeff f k := by
  simpa only [neg_one_smul, neg_one_mul] using mFourierCoeff_smul (-1) f k

/-- The Fourier multiplier formula follows from the actual derivative
word calculation; it is not the definition of the spatial operator. -/
theorem negativeLaplacianSmooth_fourier (u : SmoothVector) (k : Frequency) :
    fourier (vectorL2 (negativeLaplacianSmooth u)) k =
      stokesSymbol k • fourier (vectorL2 u) k := by
  ext i
  rw [vectorL2_fourier_component]
  change UnitAddTorus.mFourierCoeff
    (-((derivativeWord (u i) [0, 0]).val + (derivativeWord (u i) [1, 1]).val)) k =
      stokesSymbol k * fourier (vectorL2 u) k i
  rw [mFourierCoeff_neg, mFourierCoeff_add, mFourierCoeff_derivativeWord,
    mFourierCoeff_derivativeWord, vectorL2_fourier_component]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  unfold stokesSymbol
  ring

theorem negativeLaplacianSmooth_frequencyDivergence (u : SmoothVector)
    (hu : HasZeroDivergence u) (k : Frequency) :
    frequencyDivergence k (fourier (vectorL2 (negativeLaplacianSmooth u)) k) = 0 := by
  rw [negativeLaplacianSmooth_fourier, frequencyDivergence_smul,
    frequencyDivergence_eq_zero u hu, mul_zero]

/-- Actual pointwise physical solenoidality is preserved by the actual
negative Laplacian on the smooth domain. -/
theorem negativeLaplacianSmooth_hasZeroDivergence (u : SmoothVector)
    (hu : HasZeroDivergence u) : HasZeroDivergence (negativeLaplacianSmooth u) :=
  hasZeroDivergence_of_frequencyDivergence_zero _
    (negativeLaplacianSmooth_frequencyDivergence u hu)

theorem leray_negativeLaplacianSmooth (u : SmoothVector) (hu : HasZeroDivergence u) :
    leray (vectorL2 (negativeLaplacianSmooth u)) = vectorL2 (negativeLaplacianSmooth u) :=
  leray_vectorL2_of_divergence_zero _ (negativeLaplacianSmooth_hasZeroDivergence u hu)

/-- The actual Sobolev Leray map fixes this smooth negative Laplacian.
There is no bounded H^m-to-H^m differential operator hidden in the statement. -/
theorem projection_negativeLaplacianSmooth (m : ℕ) (u : SmoothVector)
    (hu : HasZeroDivergence u) :
    projection (m : ℝ) (ofSmoothVector m (negativeLaplacianSmooth u)) =
      ofSmoothVector m (negativeLaplacianSmooth u) :=
  projection_ofSmoothVector_of_divergence_zero m _
    (negativeLaplacianSmooth_hasZeroDivergence u hu)

/-- Every actual smooth negative Laplacian has zero genuine Haar mean,
without a solenoidality assumption on its input. -/
theorem negativeLaplacianSmooth_mean_zero (u : SmoothVector) :
    mean (vectorL2 (negativeLaplacianSmooth u)) = 0 := by
  rw [← fourier_zero_eq_mean, negativeLaplacianSmooth_fourier, stokesSymbol_zero, zero_smul]

theorem integral_negativeLaplacianSmooth_component (u : SmoothVector) (i : Fin 2) :
    (∫ q : Torus, (negativeLaplacianSmooth u i).val q) = 0 := by
  have h := congrArg (fun v : Coefficient => v i) (negativeLaplacianSmooth_mean_zero u)
  simpa only [vectorL2, ofContinuous_mean, vectorContinuous_apply, PiLp.zero_apply] using h

end FlowAnalysis.TorusLaplacian
