module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusSmooth
public import FlowAnalysis.TorusIntegration

@[expose] public section

/-!
# Fourier coefficients of actual torus derivatives

The derivative identity is proved by genuine integration by parts on a unit
interval after unfolding normalized Haar integration to a period square.
Periodicity cancels the boundary terms.  No division by a frequency occurs,
so the identity includes the zero frequency.  The smooth-field corollaries
apply to the actual quotient derivatives constructed in `TorusSmooth`.
-/

noncomputable section

namespace FlowAnalysis.TorusDerivatives

open MeasureTheory TorusFourier FourierLeray LocalTorusForcing TorusSmooth
open scoped ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The unit-period symbol of the actual coordinate derivative. -/
def symbol (k : Frequency) (j : Fin 2) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)

@[simp] theorem symbol_zero (j : Fin 2) : symbol 0 j = 0 := by simp [symbol]

/-- Fix the other coordinate and vary the selected coordinate. -/
def coordinateLine (j : Fin 2) (s t : ℝ) : TorusSmooth.Plane :=
  if j = 0 then (t, s) else (s, t)

/-- This is an actual one-variable derivative statement for the pullback.
The derivative is continuous because `g` is a continuous map on the torus. -/
def HasCoordinateDerivative (f g : C(Torus, ℂ)) (j : Fin 2) : Prop :=
  ∀ s t, HasDerivAt (fun r => pullback f (coordinateLine j s r))
    (pullback g (coordinateLine j s t)) t

theorem derivative_hasCoordinateDerivative (f : SmoothScalar) (j : Fin 2) :
    HasCoordinateDerivative f.val (derivative f j).val j := by
  fin_cases j
  · intro s t
    simpa [coordinateLine] using hasDerivAt_first f t s
  · intro s t
    simpa [coordinateLine] using hasDerivAt_second f s t

/-- One-dimensional integration by parts, including the zero mode. -/
theorem integral_fourier_mul_derivative (n : ℤ) {f g : ℝ → ℂ}
    (_hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) (hp : f 1 = f 0) :
    (∫ x in (0 : ℝ)..1, fourier (-n) (x : UnitAddCircle) * g x) =
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
        ∫ x in (0 : ℝ)..1, fourier (-n) (x : UnitAddCircle) * f x := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
  let χ : ℝ → ℂ := fun x => fourier (-n) (x : UnitAddCircle)
  have hχ : Continuous χ := (fourier (-n)).continuous.comp (AddCircle.continuous_mk' 1)
  have hdχ : ∀ x, HasDerivAt χ (-c * χ x) x := by
    intro x
    simpa [χ, c] using hasDerivAt_fourier_neg 1 n x
  have he : χ 1 = χ 0 := by
    change fourier (-n) ((1 : ℝ) : UnitAddCircle) = fourier (-n) ((0 : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hdχ x) (fun x _ => hd x)
    ((continuous_const.mul hχ).intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
  calc
    (∫ x in (0 : ℝ)..1, χ x * g x) =
        -(∫ x in (0 : ℝ)..1, (-c * χ x) * f x) := by
      simpa only [he, hp, sub_self, zero_sub] using h
    _ = c * ∫ x in (0 : ℝ)..1, χ x * f x := by
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      ring

theorem mFourier_pullback (k : Frequency) (p : TorusSmooth.Plane) :
    UnitAddTorus.mFourier k (toTorus p) =
      fourier (k 0) (p.1 : UnitAddCircle) * fourier (k 1) (p.2 : UnitAddCircle) := by
  simp [UnitAddTorus.mFourier, toTorus, Fin.prod_univ_two]

theorem mFourierCoeff_eq_iterated (f : C(Torus, ℂ)) (k : Frequency) :
    UnitAddTorus.mFourierCoeff f k =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        fourier (-(k 0)) (x : UnitAddCircle) *
          fourier (-(k 1)) (y : UnitAddCircle) * pullback f (x, y) := by
  change (∫ q : Torus, UnitAddTorus.mFourier (-k) q * f q) = _
  rw [TorusIntegration.integral_eq_iterated (fun q => UnitAddTorus.mFourier (-k) q * f q)
    ((UnitAddTorus.mFourier (-k)).continuous.mul f.continuous) 0 0]
  simp only [zero_add, mFourier_pullback, Pi.neg_apply, pullback]

theorem mFourierCoeff_eq_iterated_symm (f : C(Torus, ℂ)) (k : Frequency) :
    UnitAddTorus.mFourierCoeff f k =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        fourier (-(k 0)) (x : UnitAddCircle) *
          fourier (-(k 1)) (y : UnitAddCircle) * pullback f (x, y) := by
  change (∫ q : Torus, UnitAddTorus.mFourier (-k) q * f q) = _
  rw [TorusIntegration.integral_eq_iterated_symm (fun q => UnitAddTorus.mFourier (-k) q * f q)
    ((UnitAddTorus.mFourier (-k)).continuous.mul f.continuous) 0 0]
  simp only [zero_add, mFourier_pullback, Pi.neg_apply, pullback]

/-- Actual continuous coordinate derivatives have the expected Fourier
coefficient at every frequency, including zero. -/
theorem mFourierCoeff_of_hasCoordinateDerivative (f g : C(Torus, ℂ)) (j : Fin 2)
    (hd : HasCoordinateDerivative f g j) (k : Frequency) :
    UnitAddTorus.mFourierCoeff g k = symbol k j * UnitAddTorus.mFourierCoeff f k := by
  fin_cases j
  · change UnitAddTorus.mFourierCoeff g k = symbol k 0 * UnitAddTorus.mFourierCoeff f k
    rw [mFourierCoeff_eq_iterated_symm, mFourierCoeff_eq_iterated_symm,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    have hcf : Continuous (fun x => pullback f (x, y)) :=
      (f.continuous.comp toTorus_continuous).comp (continuous_id.prodMk continuous_const)
    have hcg : Continuous (fun x => pullback g (x, y)) :=
      (g.continuous.comp toTorus_continuous).comp (continuous_id.prodMk continuous_const)
    have hp : pullback f (1, y) = pullback f (0, y) := by
      simpa [Periodization.shift] using pullback_shift f (0, y) (1, 0)
    have h := integral_fourier_mul_derivative (k 0)
      (continuous_const.mul hcf) (continuous_const.mul hcg)
      (fun x => (show HasDerivAt (fun t => pullback f (t, y))
        (pullback g (x, y)) x by simpa [HasCoordinateDerivative, coordinateLine] using hd y x).const_mul
          (fourier (-(k 1)) (y : UnitAddCircle)))
      (by simp only [Pi.mul_apply, hp])
    simpa only [symbol, Pi.mul_apply, mul_assoc] using h
  · change UnitAddTorus.mFourierCoeff g k = symbol k 1 * UnitAddTorus.mFourierCoeff f k
    rw [mFourierCoeff_eq_iterated, mFourierCoeff_eq_iterated,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hcf : Continuous (fun y => pullback f (x, y)) :=
      (f.continuous.comp toTorus_continuous).comp (continuous_const.prodMk continuous_id)
    have hcg : Continuous (fun y => pullback g (x, y)) :=
      (g.continuous.comp toTorus_continuous).comp (continuous_const.prodMk continuous_id)
    have hp : pullback f (x, 1) = pullback f (x, 0) := by
      simpa [Periodization.shift] using pullback_shift f (x, 0) (0, 1)
    have h := integral_fourier_mul_derivative (k 1)
      (continuous_const.mul hcf) (continuous_const.mul hcg)
      (fun y => (show HasDerivAt (fun t => pullback f (x, t))
        (pullback g (x, y)) y by simpa [HasCoordinateDerivative, coordinateLine] using hd x y).const_mul
          (fourier (-(k 0)) (x : UnitAddCircle)))
      (by simp only [Pi.mul_apply, hp])
    simpa only [symbol, Pi.mul_apply, mul_assoc, mul_left_comm] using h

theorem mFourierCoeff_derivative (f : SmoothScalar) (j : Fin 2) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (derivative f j).val k =
      symbol k j * UnitAddTorus.mFourierCoeff f.val k :=
  mFourierCoeff_of_hasCoordinateDerivative f.val (derivative f j).val j
    (derivative_hasCoordinateDerivative f j) k

/-- The multiplier formula for every actual ordered coordinate derivative word. -/
theorem mFourierCoeff_derivativeWord (f : SmoothScalar) (js : List (Fin 2)) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (derivativeWord f js).val k =
      (js.map (symbol k)).prod * UnitAddTorus.mFourierCoeff f.val k := by
  induction js generalizing f with
  | nil => simp
  | cons j js ih =>
    rw [derivativeWord_cons, ih, mFourierCoeff_derivative]
    simp only [List.map_cons, List.prod_cons]
    ring

theorem mFourierCoeff_derivativeWord_replicate (f : SmoothScalar) (j : Fin 2)
    (m : ℕ) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (derivativeWord f (List.replicate m j)).val k =
      symbol k j ^ m * UnitAddTorus.mFourierCoeff f.val k := by
  simp [mFourierCoeff_derivativeWord]

theorem mFourierCoeff_derivativeWord_coordinates (f : SmoothScalar) (a b : ℕ)
    (k : Frequency) :
    UnitAddTorus.mFourierCoeff
        (derivativeWord f (List.replicate a 0 ++ List.replicate b 1)).val k =
      (symbol k 0 ^ a * symbol k 1 ^ b) * UnitAddTorus.mFourierCoeff f.val k := by
  simp [mFourierCoeff_derivativeWord]

/-- In particular, every actual periodic coordinate derivative has zero Haar mean. -/
theorem integral_derivative_eq_zero (f : SmoothScalar) (j : Fin 2) :
    (∫ q : Torus, (derivative f j).val q) = 0 := by
  have h := mFourierCoeff_derivative f j 0
  simpa [UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourier_zero] using h

end FlowAnalysis.TorusDerivatives
