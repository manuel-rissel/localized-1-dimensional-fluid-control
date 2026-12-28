module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothParametricIntegral
public import FlowAnalysis.CharacteristicMean
public import FlowAnalysis.TorusIntegration

@[expose] public section

/-!
# Smoothness of the actual Haar mean defect and its correction

The actual torus Haar integral is expressed as an iterated unit-cell interval
integral.  Genuine differentiation under the integral then proves smoothness
of the mean, and therefore of the mean defect.  The corrected field and
forcing are jointly smooth, and their actual transport equation follows from
the product rule without a supplied derivative of the mean defect.
-/

open MeasureTheory Set

namespace FlowAnalysis.SmoothCharacteristicMean

open SmoothParametricIntegral CharacteristicMean
open TorusFourier LocalTorusForcing TorusIntegration

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

section Integral

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Joint smoothness of the coordinate lift implies actual smooth dependence
of the probability Haar integral on time.  No derivative or smoothness of the
integral is assumed. -/
theorem torusMean_contDiff (y : ℝ → Torus → V)
    (hy : ∀ t, Continuous (y t))
    (hlift : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (ℝ × ℝ) => y p.1 (toTorus p.2))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => ∫ q : Torus, y t q) := by
  let F : (ℝ × ℝ) × ℝ → V := fun p => y p.1.1 (toTorus (p.1.2, p.2))
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hlift.comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  have hinner := contDiff_infty_intervalIntegral F hF 0 1
  have houter := contDiff_infty_intervalIntegral
    (fun p : ℝ × ℝ => ∫ z in (0 : ℝ)..1, F (p, z)) hinner 0 1
  have heq : (fun t => ∫ q : Torus, y t q) =
      fun t => ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, F ((t, x), z) := by
    funext t
    simpa only [F, zero_add] using integral_eq_iterated (y t) (hy t) 0 0
  rw [heq]
  exact houter

theorem meanDefect_contDiff (y : ℝ → Torus → V) (m : V)
    (hy : ∀ t, Continuous (y t))
    (hlift : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (ℝ × ℝ) => y p.1 (toTorus p.2))) :
    ContDiff ℝ (⊤ : ℕ∞) (meanDefect volume y m) :=
  contDiff_const.sub (torusMean_contDiff y hy hlift)

/-- This is a true derivative of the actual mean defect, whose existence has
just been proved rather than included as an interface hypothesis. -/
theorem meanDefect_hasDerivAt (y : ℝ → Torus → V) (m : V)
    (hy : ∀ t, Continuous (y t))
    (hlift : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (ℝ × ℝ) => y p.1 (toTorus p.2))) (t : ℝ) :
    HasDerivAt (meanDefect volume y m) (deriv (meanDefect volume y m) t) t :=
  ((meanDefect_contDiff y m hy hlift).differentiable (by simp) t).hasDerivAt

end Integral

section Correction

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem correctedField_contDiff (y : ℝ → E → V) (χ : E → ℝ) (ℓ : ℝ → V)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry y))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (correctedField y χ ℓ)) :=
  hy.add ((hχ.comp contDiff_snd).smul (hℓ.comp contDiff_fst))

/-- The forcing uses the actual `deriv ℓ`, and its joint smoothness follows
from that of the correction data and of the actual spatial bump derivative. -/
theorem correctedControl_contDiff (h : ℝ → E → V) (χ : E → ℝ) (ℓ : ℝ → V)
    (U : ℝ → E → E) (A : ℝ → E → V →L[ℝ] V)
    (hh : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry h))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U))
    (hA : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry A)) :
    ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry (correctedControl h χ ℓ (deriv ℓ) U A)) := by
  have hdℓ := (contDiff_infty_iff_deriv.mp hℓ).2
  have hdχ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  exact ((hh.add ((hχ.comp contDiff_snd).smul (hdℓ.comp contDiff_fst))).add
    (((hdχ.comp contDiff_snd).clm_apply hU).smul (hℓ.comp contDiff_fst))).add
    ((hχ.comp contDiff_snd).smul (hA.clm_apply (hℓ.comp contDiff_fst)))

/-- Joint smoothness supplies every time and space derivative required by
the exact product-rule correction.  The raw transport equation is the one
constructed by `EulerianCharacteristic`. -/
theorem corrected_actual_equation (y h : ℝ → E → V) (χ : E → ℝ) (ℓ : ℝ → V)
    (U : ℝ → E → E) (A : ℝ → E → V →L[ℝ] V)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry y))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (t : ℝ) (x : E)
    (heq : deriv (fun s => y s x) t + fderiv ℝ (y t) x (U t x) + A t x (y t x) = h t x) :
    deriv (fun s => correctedField y χ ℓ s x) t +
      fderiv ℝ (correctedField y χ ℓ t) x (U t x) +
      A t x (correctedField y χ ℓ t x) = correctedControl h χ ℓ (deriv ℓ) U A t x := by
  have hytime : Differentiable ℝ (fun s => y s x) :=
    (hy.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hyspace : Differentiable ℝ (y t) :=
    (hy.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  exact corrected_transport_equation y h χ ℓ (deriv ℓ) U A t x _ _
    (hytime t).hasDerivAt (hyspace x).hasFDerivAt (hχ.differentiable (by simp) x)
    (hℓ.differentiable (by simp) t).hasDerivAt heq

end Correction

end

end FlowAnalysis.SmoothCharacteristicMean
