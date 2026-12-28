module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevProduct
public import FlowAnalysis.TorusLaplacian
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section

/-!
# Actual smooth periodic synthesis from rapidly summable Fourier coefficients

The summability condition below controls every coordinate derivative word.
The series is first formed in the space of continuous functions on the
actual quotient torus. Its planar pullback is then proved smooth by uniform
summability of the genuine first derivatives and induction on the order.
Fourier coefficient recovery concerns actual integral coefficients.
-/

noncomputable section

namespace FlowAnalysis.SmoothFourierSynthesis

open MeasureTheory FourierLeray TorusFourier TorusSmooth TorusDerivatives
open SobolevProduct LocalTorusForcing
open scoped ENNReal Topology

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

def Rapid (a : Frequency → ℂ) : Prop :=
  ∀ js : List (Fin 2), Summable (fun k => ‖(js.map (symbol k)).prod * a k‖)

theorem Rapid.summable_norm {a : Frequency → ℂ} (ha : Rapid a) :
    Summable (fun k => ‖a k‖) := by
  simpa only [List.map_nil, List.prod_nil, one_mul] using ha []

theorem Rapid.coordinate {a : Frequency → ℂ} (ha : Rapid a) (j : Fin 2) :
    Rapid (fun k => symbol k j * a k) := by
  intro js
  have h := ha (j :: js)
  simp only [List.map_cons, List.prod_cons] at h
  convert h using 1
  funext k
  congr 1
  ring

/-- Bounded scalar Fourier multipliers preserve rapid summability. -/
theorem Rapid.mul_bounded {a b : Frequency → ℂ} (ha : Rapid a) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) : Rapid (fun k => b k * a k) := by
  intro js
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    ((ha js).mul_left C)
  calc
    _ = ‖b k‖ * ‖(js.map (symbol k)).prod * a k‖ := by
      rw [← norm_mul]
      congr 1
      ring
    _ ≤ _ := mul_le_mul (hb k) le_rfl (norm_nonneg _) hC

theorem smooth_coefficients_rapid (f : SmoothScalar) :
    Rapid (UnitAddTorus.mFourierCoeff f.val) := by
  intro js
  have h := smooth_component_fourier_norm_summable (fun _ => derivativeWord f js) 0
  simpa only [mFourierCoeff_derivativeWord] using h

def continuousSeries (a : Frequency → ℂ) : C(Torus, ℂ) :=
  ∑' k, a k • UnitAddTorus.mFourier k

theorem continuousSeries_summable {a : Frequency → ℂ} (ha : Rapid a) :
    Summable (fun k => a k • UnitAddTorus.mFourier k) := by
  apply Summable.of_norm
  simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using ha.summable_norm

theorem continuousSeries_apply {a : Frequency → ℂ} (ha : Rapid a) (q : Torus) :
    continuousSeries a q = ∑' k, a k * UnitAddTorus.mFourier k q := by
  exact (ContinuousMap.evalCLM ℂ q).map_tsum (continuousSeries_summable ha)

def character (k : Frequency) (p : Plane) : ℂ := UnitAddTorus.mFourier k (toTorus p)

theorem character_norm (k : Frequency) (p : Plane) : ‖character k p‖ = 1 := by
  simp only [character, UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod,
    fourier_apply, Circle.norm_coe, Finset.prod_const_one]

theorem character_continuous (k : Frequency) : Continuous (character k) :=
  (UnitAddTorus.mFourier k).continuous.comp toTorus_continuous

def planarSeries (a : Frequency → ℂ) (p : Plane) : ℂ := ∑' k, a k * character k p

theorem planarSeries_eq_pullback {a : Frequency → ℂ} (ha : Rapid a) :
    planarSeries a = pullback (continuousSeries a) := by
  funext p
  exact (continuousSeries_apply ha (toTorus p)).symm

theorem planarSeries_summable {a : Frequency → ℂ} (ha : Rapid a) (p : Plane) :
    Summable (fun k => a k * character k p) := by
  apply Summable.of_norm
  simpa only [norm_mul, character_norm, mul_one] using ha.summable_norm

theorem planarSeries_continuous {a : Frequency → ℂ} (ha : Rapid a) :
    Continuous (planarSeries a) := by
  rw [planarSeries_eq_pullback ha]
  exact (continuousSeries a).continuous.comp toTorus_continuous

def termDerivative (a : ℂ) (k : Frequency) (p : Plane) : Plane →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (symbol k 0 * a * character k p) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (symbol k 1 * a * character k p)

theorem termDerivative_apply (a : ℂ) (k : Frequency) (p d : Plane) :
    termDerivative a k p d =
      d.1 • (symbol k 0 * a * character k p) +
        d.2 • (symbol k 1 * a * character k p) := rfl

theorem term_hasFDerivAt (a : ℂ) (k : Frequency) (p : Plane) :
    HasFDerivAt (fun q => a * character k q) (termDerivative a k p) p := by
  have h₀ := (hasDerivAt_fourier 1 (k 0) p.1).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h₁ := (hasDerivAt_fourier 1 (k 1) p.2).hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h := (h₀.mul h₁).const_mul a
  convert h using 1
  · funext q
    rw [character, mFourier_pullback]
    rfl
  · apply ContinuousLinearMap.ext
    intro d
    simp [termDerivative, symbol, character, mFourier_pullback, Complex.real_smul]
    ring

theorem termDerivative_norm_le (a : ℂ) (k : Frequency) (p : Plane) :
    ‖termDerivative a k p‖ ≤ ‖symbol k 0 * a‖ + ‖symbol k 1 * a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro d
  rw [termDerivative_apply]
  calc
    _ ≤ ‖d.1 • (symbol k 0 * a * character k p)‖ +
        ‖d.2 • (symbol k 1 * a * character k p)‖ := norm_add_le _ _
    _ = ‖d.1‖ * ‖symbol k 0 * a‖ + ‖d.2‖ * ‖symbol k 1 * a‖ := by
      simp only [norm_smul, norm_mul, character_norm, mul_one]
    _ ≤ ‖d‖ * ‖symbol k 0 * a‖ + ‖d‖ * ‖symbol k 1 * a‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le d) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_snd_le d) (norm_nonneg _))
    _ = _ := by ring

theorem termDerivative_summable {a : Frequency → ℂ} (ha : Rapid a) (p : Plane) :
    Summable (fun k => termDerivative (a k) k p) :=
  Summable.of_norm_bounded
    ((ha.coordinate 0).summable_norm.add (ha.coordinate 1).summable_norm)
    (fun k => termDerivative_norm_le (a k) k p)

theorem planarSeries_hasFDerivAt {a : Frequency → ℂ} (ha : Rapid a) (p : Plane) :
    HasFDerivAt (planarSeries a) (∑' k, termDerivative (a k) k p) p :=
  hasFDerivAt_tsum
    ((ha.coordinate 0).summable_norm.add (ha.coordinate 1).summable_norm)
    (fun k p => term_hasFDerivAt (a k) k p)
    (fun k p => termDerivative_norm_le (a k) k p)
    (planarSeries_summable ha 0) p

theorem planarSeries_fderiv_apply {a : Frequency → ℂ} (ha : Rapid a) (p d : Plane) :
    fderiv ℝ (planarSeries a) p d =
      d.1 • planarSeries (fun k => symbol k 0 * a k) p +
        d.2 • planarSeries (fun k => symbol k 1 * a k) p := by
  rw [(planarSeries_hasFDerivAt ha p).fderiv]
  have he := (ContinuousLinearMap.apply ℝ ℂ d).map_tsum (termDerivative_summable ha p)
  change (∑' k, termDerivative (a k) k p) d = ∑' k, termDerivative (a k) k p d at he
  rw [he]
  simp only [termDerivative_apply]
  have hs₀ := planarSeries_summable (ha.coordinate 0) p
  have hs₁ := planarSeries_summable (ha.coordinate 1) p
  rw [(hs₀.const_smul d.1).tsum_add (hs₁.const_smul d.2),
    hs₀.tsum_const_smul d.1, hs₁.tsum_const_smul d.2]
  rfl

/-- Smoothness is proved inductively from the actual first derivative,
with uniformly summable derivative series at every stage. -/
theorem planarSeries_contDiff_nat (r : ℕ) {a : Frequency → ℂ} (ha : Rapid a) :
    ContDiff ℝ r (planarSeries a) := by
  induction r generalizing a with
  | zero => exact contDiff_zero.mpr (planarSeries_continuous ha)
  | succ r ih =>
    rw [Nat.cast_add, Nat.cast_one]
    apply contDiff_succ_iff_fderiv_apply.mpr
    refine ⟨fun p => (planarSeries_hasFDerivAt ha p).differentiableAt, ?_, ?_⟩
    · simp
    · intro d
      have heq : (fun p => fderiv ℝ (planarSeries a) p d) =
          fun p => d.1 • planarSeries (fun k => symbol k 0 * a k) p +
            d.2 • planarSeries (fun k => symbol k 1 * a k) p :=
        funext (fun p => planarSeries_fderiv_apply ha p d)
      rw [heq]
      exact ((ih (ha.coordinate 0)).const_smul d.1).add
        ((ih (ha.coordinate 1)).const_smul d.2)

theorem planarSeries_contDiff {a : Frequency → ℂ} (ha : Rapid a) :
    ContDiff ℝ (⊤ : ℕ∞) (planarSeries a) :=
  contDiff_infty.mpr (fun r => planarSeries_contDiff_nat r ha)

/-- The output is an actual smooth continuous scalar field on the torus. -/
def smoothSeries (a : Frequency → ℂ) (ha : Rapid a) : SmoothScalar :=
  ⟨continuousSeries a, by
    rw [← planarSeries_eq_pullback ha]
    exact planarSeries_contDiff ha⟩

theorem smoothSeries_pullback (a : Frequency → ℂ) (ha : Rapid a) :
    pullback (smoothSeries a ha).val = planarSeries a :=
  (planarSeries_eq_pullback ha).symm

/-- The actual Fourier coefficient integral is a continuous linear
functional on continuous quotient functions. -/
def coefficientCLM (k : Frequency) : C(Torus, ℂ) →L[ℂ] ℂ :=
  (innerSL ℂ (UnitAddTorus.mFourierBasis k)).comp
    (ContinuousMap.toLp 2 (volume : Measure Torus) ℂ)

theorem coefficientCLM_apply (k : Frequency) (f : C(Torus, ℂ)) :
    coefficientCLM k f = UnitAddTorus.mFourierCoeff f k := by
  change inner ℂ (UnitAddTorus.mFourierBasis k) (f.toLp 2 volume ℂ) = _
  rw [← HilbertBasis.repr_apply_apply, UnitAddTorus.mFourierBasis_repr,
    UnitAddTorus.mFourierCoeff_toLp]

theorem coefficientCLM_character (k l : Frequency) :
    coefficientCLM k (UnitAddTorus.mFourier l) = if l = k then 1 else 0 := by
  classical
  rw [coefficientCLM_apply, ← UnitAddTorus.mFourierCoeff_toLp,
    ← UnitAddTorus.mFourierBasis_repr]
  change UnitAddTorus.mFourierBasis.repr (UnitAddTorus.mFourierLp 2 l) k = _
  rw [← UnitAddTorus.coe_mFourierBasis, HilbertBasis.repr_self, lp.single_apply]
  simp only [Pi.single_apply, eq_comm]

theorem continuousSeries_fourier {a : Frequency → ℂ} (ha : Rapid a) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (continuousSeries a) k = a k := by
  classical
  rw [← coefficientCLM_apply, continuousSeries,
    (coefficientCLM k).map_tsum (continuousSeries_summable ha)]
  simp only [map_smul, coefficientCLM_character, smul_eq_mul]
  simp

theorem smoothSeries_fourier (a : Frequency → ℂ) (ha : Rapid a) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (smoothSeries a ha).val k = a k :=
  continuousSeries_fourier ha k

end FlowAnalysis.SmoothFourierSynthesis
