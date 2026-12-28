module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevDerivativeBounds

@[expose] public section

/-!
# Actual torus L2 estimates for weighted characteristic pullbacks

These estimates use the project's genuine torus L2 classes and normalized
Haar integral.  A volume-preserving continuous map acts isometrically on
continuous fields in this L2 norm, and a continuous operator-valued weight
gives a bound independent of the endpoint field.  Two characteristic
pullbacks and their actual Leray projections inherit the endpoint-linear
bound.  The geometric volume-preservation hypothesis is explicit.
-/

noncomputable section

namespace FlowAnalysis.TorusL2Pullback

open MeasureTheory FourierLeray TorusFourier TorusSmooth SmoothSobolev

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def pullback (Φ : C(Torus, Torus)) (f : C(Torus, Coefficient)) :
    C(Torus, Coefficient) := f.comp Φ

@[simp] theorem pullback_apply (Φ : C(Torus, Torus)) (f : C(Torus, Coefficient))
    (q : Torus) : pullback Φ f q = f (Φ q) := rfl

def weightedPullback (A : C(Torus, Coefficient →L[ℝ] Coefficient))
    (Φ : C(Torus, Torus)) (f : C(Torus, Coefficient)) : C(Torus, Coefficient) :=
  ⟨fun q => A q (f (Φ q)), A.continuous.clm_apply (f.continuous.comp Φ.continuous)⟩

@[simp] theorem weightedPullback_apply
    (A : C(Torus, Coefficient →L[ℝ] Coefficient))
    (Φ : C(Torus, Torus)) (f : C(Torus, Coefficient)) (q : Torus) :
    weightedPullback A Φ f q = A q (f (Φ q)) := rfl

theorem integral_comp (Φ : C(Torus, Torus))
    (hΦ : MeasurePreserving Φ (volume : Measure Torus) volume)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(Torus, E)) : (∫ q : Torus, f (Φ q)) = ∫ q : Torus, f q := by
  rw [← MeasureTheory.integral_map hΦ.measurable.aemeasurable]
  · rw [hΦ.map_eq]
  · rw [hΦ.map_eq]
    exact f.continuous.aestronglyMeasurable

/-- The composition is an isometry for the genuine torus L2 norm. -/
theorem norm_pullback (Φ : C(Torus, Torus))
    (hΦ : MeasurePreserving Φ (volume : Measure Torus) volume)
    (f : C(Torus, Coefficient)) :
    ‖ofContinuous (pullback Φ f)‖ = ‖ofContinuous f‖ := by
  have hsq : ‖ofContinuous (pullback Φ f)‖ ^ 2 = ‖ofContinuous f‖ ^ 2 := by
    rw [ofContinuous_norm_sq, ofContinuous_norm_sq]
    exact integral_comp Φ hΦ ⟨fun q => ‖f q‖ ^ 2, f.continuous.norm.pow 2⟩
  nlinarith [norm_nonneg (ofContinuous (pullback Φ f)), norm_nonneg (ofContinuous f)]

/-- The actual componentwise Haar mean is preserved as well. -/
theorem mean_pullback (Φ : C(Torus, Torus))
    (hΦ : MeasurePreserving Φ (volume : Measure Torus) volume)
    (f : C(Torus, Coefficient)) :
    mean (ofContinuous (pullback Φ f)) = mean (ofContinuous f) := by
  apply PiLp.ext
  intro i
  rw [ofContinuous_mean, ofContinuous_mean]
  exact integral_comp Φ hΦ ⟨fun q => f q i, by fun_prop⟩

theorem norm_weightedPullback_pointwise
    (A : C(Torus, Coefficient →L[ℝ] Coefficient))
    (Φ : C(Torus, Torus)) (f : C(Torus, Coefficient)) (q : Torus) :
    ‖weightedPullback A Φ f q‖ ≤ ‖A‖ * ‖f (Φ q)‖ :=
  ((A q).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm q) (norm_nonneg _))

theorem norm_weightedPullback_sq_le
    (A : C(Torus, Coefficient →L[ℝ] Coefficient))
    (Φ : C(Torus, Torus))
    (hΦ : MeasurePreserving Φ (volume : Measure Torus) volume)
    (f : C(Torus, Coefficient)) :
    ‖ofContinuous (weightedPullback A Φ f)‖ ^ 2 ≤
      ‖A‖ ^ 2 * ‖ofContinuous f‖ ^ 2 := by
  rw [ofContinuous_norm_sq, ofContinuous_norm_sq]
  have hcont : Continuous (fun q : Torus => ‖f (Φ q)‖ ^ 2) :=
    (f.continuous.comp Φ.continuous).norm.pow 2
  have hi : Integrable (fun q : Torus => ‖f (Φ q)‖ ^ 2) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ q : Torus, ‖A‖ ^ 2 * ‖f (Φ q)‖ ^ 2 := by
      apply integral_mono
        (((weightedPullback A Φ f).continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (hi.const_mul _)
      intro q
      simpa only [Pi.pow_apply, mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_weightedPullback_pointwise A Φ f q) 2
    _ = _ := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      exact integral_comp Φ hΦ ⟨fun q => ‖f q‖ ^ 2, f.continuous.norm.pow 2⟩

/-- The coefficient norm is fixed before the endpoint field; no endpoint
supremum or higher derivative occurs in this true L2 estimate. -/
theorem norm_weightedPullback_le
    (A : C(Torus, Coefficient →L[ℝ] Coefficient))
    (Φ : C(Torus, Torus))
    (hΦ : MeasurePreserving Φ (volume : Measure Torus) volume)
    (f : C(Torus, Coefficient)) :
    ‖ofContinuous (weightedPullback A Φ f)‖ ≤ ‖A‖ * ‖ofContinuous f‖ := by
  have h := norm_weightedPullback_sq_le A Φ hΦ f
  nlinarith [norm_nonneg (ofContinuous (weightedPullback A Φ f)),
    mul_nonneg (norm_nonneg A) (norm_nonneg (ofContinuous f))]

theorem norm_leray_weightedPullback_le
    (A : C(Torus, Coefficient →L[ℝ] Coefficient))
    (Φ : C(Torus, Torus))
    (hΦ : MeasurePreserving Φ (volume : Measure Torus) volume)
    (f : C(Torus, Coefficient)) :
    ‖leray (ofContinuous (weightedPullback A Φ f))‖ ≤ ‖A‖ * ‖ofContinuous f‖ :=
  (leray_norm_le _).trans (norm_weightedPullback_le A Φ hΦ f)

theorem weightedPullback_add
    (A : C(Torus, Coefficient →L[ℝ] Coefficient))
    (Φ : C(Torus, Torus)) (f g : C(Torus, Coefficient)) :
    weightedPullback A Φ (f + g) = weightedPullback A Φ f + weightedPullback A Φ g := by
  ext q i
  change (A q (f (Φ q) + g (Φ q))) i = (A q (f (Φ q)) + A q (g (Φ q))) i
  rw [map_add]

theorem weightedPullback_sub
    (A : C(Torus, Coefficient →L[ℝ] Coefficient))
    (Φ : C(Torus, Torus)) (f g : C(Torus, Coefficient)) :
    weightedPullback A Φ (f - g) = weightedPullback A Φ f - weightedPullback A Φ g := by
  ext q i
  change (A q (f (Φ q) - g (Φ q))) i = (A q (f (Φ q)) - A q (g (Φ q))) i
  rw [map_sub]

theorem norm_weightedPullback_sub_le
    (A : C(Torus, Coefficient →L[ℝ] Coefficient))
    (Φ : C(Torus, Torus))
    (hΦ : MeasurePreserving Φ (volume : Measure Torus) volume)
    (f g : C(Torus, Coefficient)) :
    ‖ofContinuous (weightedPullback A Φ f) - ofContinuous (weightedPullback A Φ g)‖ ≤
      ‖A‖ * ‖ofContinuous f - ofContinuous g‖ := by
  have h := norm_weightedPullback_le A Φ hΦ (f - g)
  rw [weightedPullback_sub] at h
  have hsub (u v : C(Torus, Coefficient)) :
      ofContinuous (u - v) = ofContinuous u - ofContinuous v :=
    LocalTorusForcing.ofContinuousLinearMap.map_sub u v
  simpa only [hsub] using h

/-- The characteristic formula is a sum of two such endpoint pullbacks.
Its constant is determined solely by the fixed coefficient fields. -/
theorem norm_two_weightedPullbacks_le
    (A B : C(Torus, Coefficient →L[ℝ] Coefficient))
    (Φ Ψ : C(Torus, Torus))
    (hΦ : MeasurePreserving Φ (volume : Measure Torus) volume)
    (hΨ : MeasurePreserving Ψ (volume : Measure Torus) volume)
    (f g : C(Torus, Coefficient)) :
    ‖ofContinuous (weightedPullback A Φ f) + ofContinuous (weightedPullback B Ψ g)‖ ≤
      max ‖A‖ ‖B‖ * (‖ofContinuous f‖ + ‖ofContinuous g‖) := by
  calc
    _ ≤ ‖ofContinuous (weightedPullback A Φ f)‖ +
        ‖ofContinuous (weightedPullback B Ψ g)‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖ofContinuous f‖ + ‖B‖ * ‖ofContinuous g‖ :=
      add_le_add (norm_weightedPullback_le A Φ hΦ f) (norm_weightedPullback_le B Ψ hΨ g)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem norm_leray_two_weightedPullbacks_le
    (A B : C(Torus, Coefficient →L[ℝ] Coefficient))
    (Φ Ψ : C(Torus, Torus))
    (hΦ : MeasurePreserving Φ (volume : Measure Torus) volume)
    (hΨ : MeasurePreserving Ψ (volume : Measure Torus) volume)
    (f g : C(Torus, Coefficient)) :
    ‖leray (ofContinuous (weightedPullback A Φ f) +
      ofContinuous (weightedPullback B Ψ g))‖ ≤
      max ‖A‖ ‖B‖ * (‖ofContinuous f‖ + ‖ofContinuous g‖) :=
  (leray_norm_le _).trans (norm_two_weightedPullbacks_le A B Φ Ψ hΦ hΨ f g)

/-- The same statement uses the genuine H0 norms of actual smooth endpoints,
via the proved Fourier H0/L2 identification. -/
theorem norm_two_weightedPullbacks_smooth_le
    (A B : C(Torus, Coefficient →L[ℝ] Coefficient))
    (Φ Ψ : C(Torus, Torus))
    (hΦ : MeasurePreserving Φ (volume : Measure Torus) volume)
    (hΨ : MeasurePreserving Ψ (volume : Measure Torus) volume)
    (f g : SmoothVector) :
    ‖ofContinuous (weightedPullback A Φ (vectorContinuous f)) +
      ofContinuous (weightedPullback B Ψ (vectorContinuous g))‖ ≤
      max ‖A‖ ‖B‖ * (‖ofSmoothVector 0 f‖ + ‖ofSmoothVector 0 g‖) := by
  simpa only [SobolevScale.norm_ofSmoothVector_zero, vectorL2] using
    norm_two_weightedPullbacks_le A B Φ Ψ hΦ hΨ (vectorContinuous f) (vectorContinuous g)

end FlowAnalysis.TorusL2Pullback
