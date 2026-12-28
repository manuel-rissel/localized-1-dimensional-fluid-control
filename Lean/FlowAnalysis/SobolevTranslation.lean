module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothSobolev
public import FlowAnalysis.TorusConvolution

@[expose] public section

/-!
# Actual translations of smooth torus fields in Sobolev spaces

Translations are constructed by shifting the actual smooth planar pullback
and descending it to the quotient.  They agree pointwise with translation
on the actual torus.  Actual Fréchet derivatives commute with these shifts.
Continuity of the translation parameter in every integer Sobolev norm follows
from uniform convergence of the finitely many actual coordinate derivatives
and the physical derivative-energy estimate proved in `SmoothSobolev`.
-/

noncomputable section

namespace FlowAnalysis.SobolevTranslation

open Set Filter TorusFourier TorusSmooth SmoothSobolev Concentration
open LocalTorusForcing
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- Actual translation by `z`, with the pullback evaluated at `p-z`. -/
def translateScalar (f : SmoothScalar) (z : Plane) : SmoothScalar :=
  ofPeriodic (fun p => pullback f.val (p - z))
    (f.property.comp (contDiff_id.sub contDiff_const))
    (fun p n => by
      rw [show p + Periodization.shift 1 n - z =
        (p - z) + Periodization.shift 1 n by abel]
      exact pullback_shift f.val (p - z) n)

@[simp] theorem translateScalar_pullback (f : SmoothScalar) (z : Plane) :
    pullback (translateScalar f z).val = fun p => pullback f.val (p - z) := rfl

theorem translateScalar_apply (f : SmoothScalar) (z : Plane) (q : Torus) :
    (translateScalar f z).val q = f.val (q - toTorus z) := by
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  change f.val (toTorus (p - z)) = _
  rw [TorusConvolution.toTorus_sub]

@[simp] theorem translateScalar_zero (f : SmoothScalar) : translateScalar f 0 = f := by
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  change f.val (toTorus (p - 0)) = f.val (toTorus p)
  rw [sub_zero]

/-- Every actual derivative word commutes with translation. No formal
multiplier differentiation is used for this identity. -/
theorem directionalWord_translate (f : Plane → ℂ) (z : Plane) (vs : List Plane) :
    directionalWord vs (fun p => f (p - z)) =
      fun p => directionalWord vs f (p - z) := by
  induction vs generalizing f with
  | nil => rfl
  | cons d vs ih =>
    simp only [directionalWord]
    have heq : (fun p => fderiv ℝ (fun q => f (q - z)) p d) =
        fun p => fderiv ℝ f (p - z) d := by
      funext p
      rw [fderiv_comp_sub]
    rw [heq]
    exact ih (fun p => fderiv ℝ f p d)

theorem derivativeWord_translateScalar (f : SmoothScalar) (z : Plane)
    (js : List (Fin 2)) :
    derivativeWord (translateScalar f z) js = translateScalar (derivativeWord f js) z := by
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  change pullback (derivativeWord (translateScalar f z) js).val p =
    pullback (translateScalar (derivativeWord f js) z).val p
  rw [derivativeWord_pullback, translateScalar_pullback,
    directionalWord_translate, translateScalar_pullback, derivativeWord_pullback]

/-- The translation family is continuous in the actual uniform norm on
continuous quotient functions. Compactness of the quotient is built into
the continuous-map topology. -/
theorem continuous_translateScalar (f : SmoothScalar) :
    Continuous (fun z : Plane => (translateScalar f z).val) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : Plane × Torus => (translateScalar f x.1).val x.2)
  simp_rw [translateScalar_apply]
  exact f.val.continuous.comp
    (continuous_snd.sub (toTorus_continuous.comp continuous_fst))

theorem tendstoUniformly_translateScalar_pullback (f : SmoothScalar) (z₀ : Plane) :
    TendstoUniformly (fun z => pullback (translateScalar f z).val)
      (pullback (translateScalar f z₀).val) (𝓝 z₀) := by
  have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    ((continuous_translateScalar f).tendsto z₀) univ isCompact_univ
  exact (tendstoUniformlyOn_univ.mp h).comp toTorus

/-- Componentwise translation of an actual smooth quotient vector field. -/
def translateVector (u : SmoothVector) (z : Plane) : SmoothVector :=
  fun i => translateScalar (u i) z

@[simp] theorem translateVector_pullback (u : SmoothVector) (z : Plane) (i : Fin 2) :
    pullback (translateVector u z i).val = fun p => pullback (u i).val (p - z) := rfl

theorem translateVector_apply (u : SmoothVector) (z : Plane) (q : Torus) (i : Fin 2) :
    (translateVector u z i).val q = (u i).val (q - toTorus z) :=
  translateScalar_apply (u i) z q

theorem vectorContinuous_translateVector (u : SmoothVector) (z : Plane) (q : Torus) :
    vectorContinuous (translateVector u z) q = vectorContinuous u (q - toTorus z) := by
  ext i
  exact translateVector_apply u z q i

theorem continuous_translateContinuous (u : SmoothVector) :
    Continuous (fun z : Plane => vectorContinuous (translateVector u z)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : Plane × Torus => vectorContinuous (translateVector u x.1) x.2)
  simp_rw [vectorContinuous_translateVector]
  exact (vectorContinuous u).continuous.comp
    (continuous_snd.sub (toTorus_continuous.comp continuous_fst))

theorem directionalWord_translateVector_coordinates (u : SmoothVector) (z : Plane)
    (m : ℕ) (a : PeriodicSobolev.MultiIndex m) (i : Fin 2) :
    directionalWord (PeriodicSobolev.coordinateWord m a)
        (pullback (translateVector u z i).val) =
      pullback (translateScalar (derivativeWord (u i) (coordinateIndices m a)) z).val := by
  rw [translateVector_pullback, directionalWord_translate, translateScalar_pullback,
    derivativeWord_pullback, coordinateIndices_map]

/-- Translation as an actual Sobolev element; membership follows from actual
smoothness, not a supplied Sobolev regularity assumption. -/
def translateSobolev (m : ℕ) (u : SmoothVector) (z : Plane) :
    TorusSobolev.Sobolev (m : ℝ) := ofSmoothVector m (translateVector u z)

@[simp] theorem translateSobolev_underlying (m : ℕ) (u : SmoothVector) (z : Plane) :
    (translateSobolev m u z).val = vectorL2 (translateVector u z) := rfl

@[simp] theorem translateSobolev_zero (m : ℕ) (u : SmoothVector) :
    translateSobolev m u 0 = ofSmoothVector m u := by
  have h : translateVector u 0 = u := by
    funext i
    exact translateScalar_zero (u i)
  rw [translateSobolev, h]

/-- Actual H^m continuity of the translation parameter, proved from the
finite physical derivative-energy estimate. -/
theorem continuous_translateSobolev (m : ℕ) (u : SmoothVector) :
    Continuous (translateSobolev m u) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  apply tendsto_ofSmoothVector_of_coordinate_derivatives m (translateVector u)
    (translateVector u z₀)
  intro a i
  simp_rw [directionalWord_translateVector_coordinates]
  exact tendstoUniformly_translateScalar_pullback (derivativeWord (u i) (coordinateIndices m a)) z₀

section Fourier

open MeasureTheory FourierLeray

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The spatial character law, distinguished from addition of frequencies. -/
theorem mFourier_apply_add (k : Frequency) (p q : Torus) :
    UnitAddTorus.mFourier k (p + q) =
      UnitAddTorus.mFourier k p * UnitAddTorus.mFourier k q := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply,
    _root_.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
    Finset.prod_mul_distrib]

theorem mFourier_apply_norm (k : Frequency) (q : Torus) :
    ‖UnitAddTorus.mFourier k q‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, _root_.fourier_apply,
    norm_prod, Circle.norm_coe, Finset.prod_const_one]

/-- The Fourier phase of an actual translated quotient function. The sign
is determined by the convention `u(p-z)` and Haar change of variables. -/
theorem mFourierCoeff_translateScalar (f : SmoothScalar) (z : Plane) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (translateScalar f z).val k =
      UnitAddTorus.mFourier (-k) (toTorus z) * UnitAddTorus.mFourierCoeff f.val k := by
  simp only [UnitAddTorus.mFourierCoeff, translateScalar_apply, smul_eq_mul]
  calc
    (∫ q : Torus, UnitAddTorus.mFourier (-k) q * f.val (q - toTorus z)) =
        ∫ q : Torus, UnitAddTorus.mFourier (-k) (q + toTorus z) *
          f.val (q + toTorus z - toTorus z) :=
      (integral_add_right_eq_self
        (fun q : Torus => UnitAddTorus.mFourier (-k) q * f.val (q - toTorus z))
        (toTorus z)).symm
    _ = UnitAddTorus.mFourier (-k) (toTorus z) *
        ∫ q : Torus, UnitAddTorus.mFourier (-k) q * f.val q := by
      simp only [add_sub_cancel_right, mFourier_apply_add]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with q
      ring

theorem vectorL2_translate_fourier (u : SmoothVector) (z : Plane) (k : Frequency) :
    fourier (vectorL2 (translateVector u z)) k =
      UnitAddTorus.mFourier (-k) (toTorus z) • fourier (vectorL2 u) k := by
  ext i
  rw [vectorL2_fourier_component]
  change UnitAddTorus.mFourierCoeff (translateScalar (u i) z).val k =
    UnitAddTorus.mFourier (-k) (toTorus z) * fourier (vectorL2 u) k i
  rw [mFourierCoeff_translateScalar, vectorL2_fourier_component]

/-- Actual smooth translation preserves every integer Sobolev norm. -/
theorem norm_translateSobolev (m : ℕ) (u : SmoothVector) (z : Plane) :
    ‖translateSobolev m u z‖ = ‖ofSmoothVector m u‖ := by
  have hs : ‖translateSobolev m u z‖ ^ 2 = ‖ofSmoothVector m u‖ ^ 2 := by
    rw [TorusSobolev.norm_sq_eq_weighted_sum, TorusSobolev.norm_sq_eq_weighted_sum]
    apply tsum_congr
    intro k
    change ‖(sobolevWeight (m : ℝ) k : ℂ) • fourier (vectorL2 (translateVector u z)) k‖ ^ 2 =
      ‖(sobolevWeight (m : ℝ) k : ℂ) • fourier (vectorL2 u) k‖ ^ 2
    rw [vectorL2_translate_fourier]
    simp only [norm_smul, mFourier_apply_norm, one_mul]
  nlinarith [norm_nonneg (translateSobolev m u z), norm_nonneg (ofSmoothVector m u)]

end Fourier

end FlowAnalysis.SobolevTranslation
