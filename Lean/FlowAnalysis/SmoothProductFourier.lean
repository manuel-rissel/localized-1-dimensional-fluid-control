module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothFourierSynthesis

@[expose] public section

/-!
# Fourier convolution for the actual pointwise product of smooth fields

The Fourier series is reconstructed in the uniform norm of continuous
functions on the quotient torus. Multiplication by the second function and
the genuine integral Fourier coefficient are continuous operations, so the
coefficient convolution follows without exchanging an unproved series and
integral. Both the sum and its convergence are proved.
-/

noncomputable section

namespace FlowAnalysis.SmoothProductFourier

open MeasureTheory FourierLeray TorusFourier TorusSmooth SmoothFourierSynthesis
open SmoothSobolev SobolevProduct

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem coefficientCLM_character_mul (k l : Frequency) (g : C(Torus, ℂ)) :
    coefficientCLM k (UnitAddTorus.mFourier l * g) =
      UnitAddTorus.mFourierCoeff g (k - l) := by
  rw [coefficientCLM_apply]
  unfold UnitAddTorus.mFourierCoeff
  congr 1
  funext q
  change UnitAddTorus.mFourier (-k) q * (UnitAddTorus.mFourier l q * g q) =
    UnitAddTorus.mFourier (-(k - l)) q * g q
  rw [← mul_assoc, ← UnitAddTorus.mFourier_add]
  have he : -k + l = -(k - l) := by abel
  rw [he]

theorem coefficientCLM_smul_character_mul (k l : Frequency) (a : ℂ)
    (g : C(Torus, ℂ)) :
    coefficientCLM k ((a • UnitAddTorus.mFourier l) * g) =
      a * UnitAddTorus.mFourierCoeff g (k - l) := by
  rw [smul_mul_assoc, map_smul, coefficientCLM_character_mul]
  rfl

/-- The actual coefficient convolution is a convergent complex series. -/
theorem hasSum_product_coefficients (f g : SmoothScalar) (k : Frequency) :
    HasSum (fun l => UnitAddTorus.mFourierCoeff f.val l *
      UnitAddTorus.mFourierCoeff g.val (k - l))
      (UnitAddTorus.mFourierCoeff (f.val * g.val) k) := by
  have hf := UnitAddTorus.hasSum_mFourier_series_of_summable
    (smooth_coefficients_rapid f).summable_norm.of_norm
  have h := (coefficientCLM k).hasSum (hf.mul_right g.val)
  simp only [coefficientCLM_smul_character_mul] at h
  rw [coefficientCLM_apply] at h
  exact h

theorem product_coefficients_summable (f g : SmoothScalar) (k : Frequency) :
    Summable (fun l => UnitAddTorus.mFourierCoeff f.val l *
      UnitAddTorus.mFourierCoeff g.val (k - l)) :=
  (hasSum_product_coefficients f g k).summable

theorem product_fourier (f g : SmoothScalar) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (f.val * g.val) k =
      ∑' l, UnitAddTorus.mFourierCoeff f.val l *
        UnitAddTorus.mFourierCoeff g.val (k - l) :=
  (hasSum_product_coefficients f g k).tsum_eq.symm

end FlowAnalysis.SmoothProductFourier
