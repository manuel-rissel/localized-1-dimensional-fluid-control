module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodFourier
public import FlowAnalysis.TorusReal

@[expose] public section

/-!
# Actual rough L2 fields on a positive-period quotient torus

The spaces in this module are genuine componentwise Lp equivalence classes
on the period-L quotient, with its normalized Haar measure. Composition with
the quotient scaling homeomorphism gives a surjective linear isometry onto
the existing unit-torus L2 space. Both directions are identified almost
everywhere with the actual composition of measurable representatives.

The Fourier coefficients and means are defined by actual period-L integrals.
Their identities with the unit-torus pullback are proved using change of
variables. Smooth compatibility, actual almost-everywhere reality, and the
component integral formula for the norm are proved as well. No velocity
amplitude or time rescaling is included in this amplitude-free coordinate map.
-/

noncomputable section

namespace FlowAnalysis.PeriodL2

open MeasureTheory PeriodGeometry PeriodFourier FourierLeray
open scoped ENNReal ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev ScalarL2 {L : ℝ} (hL : 0 < L) := Lp ℂ 2 (haar hL)
abbrev Space {L : ℝ} (hL : 0 < L) := PiLp 2 (fun _ : Fin 2 => ScalarL2 hL)

theorem inverse_measurePreserving {L : ℝ} (hL : 0 < L) :
    MeasurePreserving (torusScale hL).symm (haar hL)
      (volume : Measure TorusFourier.Torus) :=
  MeasurePreserving.symm (torusScale hL).toMeasurableEquiv
    (torusScale_measurePreserving hL)

/-- Amplitude-free composition with the actual quotient scaling map. -/
def scalarPullbackMap {L : ℝ} (hL : 0 < L) :
    ScalarL2 hL →ₗᵢ[ℂ] TorusFourier.ScalarL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (torusScale hL) (torusScale_measurePreserving hL)

/-- Amplitude-free composition with the inverse quotient scaling map. -/
def scalarPushforwardMap {L : ℝ} (hL : 0 < L) :
    TorusFourier.ScalarL2 →ₗᵢ[ℂ] ScalarL2 hL :=
  Lp.compMeasurePreservingₗᵢ ℂ (torusScale hL).symm (inverse_measurePreserving hL)

theorem scalarPullbackMap_ae {L : ℝ} (hL : 0 < L) (u : ScalarL2 hL) :
    (fun q => scalarPullbackMap hL u q) =ᵐ[volume]
      (fun q => u (torusScale hL q)) :=
  Lp.coeFn_compMeasurePreserving u (torusScale_measurePreserving hL)

theorem scalarPushforwardMap_ae {L : ℝ} (hL : 0 < L) (v : TorusFourier.ScalarL2) :
    (fun q => scalarPushforwardMap hL v q) =ᵐ[haar hL]
      (fun q => v ((torusScale hL).symm q)) :=
  Lp.coeFn_compMeasurePreserving v (inverse_measurePreserving hL)

theorem scalarPushforward_pullback {L : ℝ} (hL : 0 < L) (u : ScalarL2 hL) :
    scalarPushforwardMap hL (scalarPullbackMap hL u) = u := by
  apply Lp.ext
  filter_upwards [scalarPushforwardMap_ae hL (scalarPullbackMap hL u),
    (inverse_measurePreserving hL).quasiMeasurePreserving.ae
      (scalarPullbackMap_ae hL u)] with q hq hp
  exact hq.trans (by simpa only [(torusScale hL).apply_symm_apply] using hp)

theorem scalarPullback_pushforward {L : ℝ} (hL : 0 < L) (v : TorusFourier.ScalarL2) :
    scalarPullbackMap hL (scalarPushforwardMap hL v) = v := by
  apply Lp.ext
  filter_upwards [scalarPullbackMap_ae hL (scalarPushforwardMap hL v),
    (torusScale_measurePreserving hL).quasiMeasurePreserving.ae
      (scalarPushforwardMap_ae hL v)] with q hq hp
  exact hq.trans (by simpa only [(torusScale hL).symm_apply_apply] using hp)

/-- The actual scalar rough L2 coordinate change is a linear isometry equivalence. -/
def scalarPullback {L : ℝ} (hL : 0 < L) :
    ScalarL2 hL ≃ₗᵢ[ℂ] TorusFourier.ScalarL2 where
  toLinearEquiv := {
    toLinearMap := (scalarPullbackMap hL).toLinearMap
    invFun := scalarPushforwardMap hL
    left_inv := scalarPushforward_pullback hL
    right_inv := scalarPullback_pushforward hL }
  norm_map' := (scalarPullbackMap hL).norm_map

/-- The two actual component classes, with their Euclidean product norm. -/
def pullback {L : ℝ} (hL : 0 < L) : Space hL ≃ₗᵢ[ℂ] TorusFourier.TorusL2 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin 2 => scalarPullback hL)

@[simp] theorem pullback_component {L : ℝ} (hL : 0 < L) (u : Space hL) (i : Fin 2) :
    pullback hL u i = scalarPullbackMap hL (u i) := rfl

@[simp] theorem pullback_symm_component {L : ℝ} (hL : 0 < L)
    (v : TorusFourier.TorusL2) (i : Fin 2) :
    (pullback hL).symm v i = scalarPushforwardMap hL (v i) := rfl

theorem pullback_component_ae {L : ℝ} (hL : 0 < L) (u : Space hL) (i : Fin 2) :
    (fun q => pullback hL u i q) =ᵐ[volume] (fun q => u i (torusScale hL q)) :=
  scalarPullbackMap_ae hL (u i)

theorem pullback_symm_component_ae {L : ℝ} (hL : 0 < L)
    (v : TorusFourier.TorusL2) (i : Fin 2) :
    (fun q => (pullback hL).symm v i q) =ᵐ[haar hL]
      (fun q => v i ((torusScale hL).symm q)) :=
  scalarPushforwardMap_ae hL (v i)

/-- Continuous physical quotient fields embedded into their actual rough classes. -/
def ofContinuous {L : ℝ} (hL : 0 < L)
    (f : C(PeriodGeometry.Torus L, Coefficient)) : Space hL := by
  letI : Fact (0 < L) := ⟨hL⟩
  exact WithLp.toLp 2 (fun i =>
    (⟨fun q => f q i, (show Continuous (fun q : PeriodGeometry.Torus L => f q i) by
      fun_prop)⟩ : C(PeriodGeometry.Torus L, ℂ)).toLp 2 (haar hL) ℂ)

theorem ofContinuous_component_ae {L : ℝ} (hL : 0 < L)
    (f : C(PeriodGeometry.Torus L, Coefficient)) (i : Fin 2) :
    (fun q => ofContinuous hL f i q) =ᵐ[haar hL] (fun q => f q i) := by
  let : Fact (0 < L) := ⟨hL⟩
  exact (⟨fun q => f q i, (show Continuous (fun q : PeriodGeometry.Torus L => f q i) by
    fun_prop)⟩ : C(PeriodGeometry.Torus L, ℂ)).coeFn_toAEEqFun (haar hL)

theorem pullback_ofContinuous {L : ℝ} (hL : 0 < L)
    (f : C(PeriodGeometry.Torus L, Coefficient)) :
    pullback hL (ofContinuous hL f) = TorusFourier.ofContinuous
      (f.comp ⟨torusScale hL, (torusScale hL).continuous⟩) := by
  ext1 i
  apply Lp.ext
  filter_upwards [pullback_component_ae hL (ofContinuous hL f) i,
    (torusScale_measurePreserving hL).quasiMeasurePreserving.ae
      (ofContinuous_component_ae hL f i),
    TorusFourier.ofContinuous_component_ae
      (f.comp ⟨torusScale hL, (torusScale hL).continuous⟩) i] with q hp hf hu
  exact hp.trans (hf.trans hu.symm)

/-- The rough period-L class of the actual smooth physical velocity. -/
def smooth {L : ℝ} (hL : 0 < L) (u : PeriodGeometry.Field L) : Space hL :=
  ofContinuous hL (vectorQuotient hL u)

theorem pullback_smooth {L : ℝ} (hL : 0 < L) (u : PeriodGeometry.Field L) (m : ℕ) :
    pullback hL (smooth hL u) = (PeriodFourier.realize hL m u).val := by
  rw [smooth, pullback_ofContinuous]
  change TorusFourier.ofContinuous _ = TorusFourier.ofContinuous
    (TorusSmooth.vectorContinuous (SobolevLens.ofPeriodicPlanar (PeriodGeometry.pullback hL u)
      (RealSmoothSobolev.smooth _) (RealSmoothSobolev.periodic _)))
  congr 1
  ext q i
  exact congrArg (fun z : Coefficient => z i) (vectorQuotient_scale hL u q)

/-- Integral Fourier coefficients of arbitrary period-L L2 equivalence classes. -/
def coefficient {L : ℝ} (hL : 0 < L) (u : Space hL) (k : Frequency) : Coefficient :=
  WithLp.toLp 2 (fun i => ∫ q, character hL (-k) q * u i q ∂haar hL)

theorem coefficient_pullback {L : ℝ} (hL : 0 < L) (u : Space hL) (k : Frequency) :
    coefficient hL u k = TorusFourier.fourier (pullback hL u) k := by
  ext i
  change (∫ q, character hL (-k) q * u i q ∂haar hL) = _
  rw [TorusFourier.fourier_integral, ← integral_scale hL]
  apply integral_congr_ae
  filter_upwards [pullback_component_ae hL u i] with q hq
  rw [character_scale, hq]

theorem coefficient_smooth {L : ℝ} (hL : 0 < L)
    (u : PeriodGeometry.Field L) (k : Frequency) :
    coefficient hL (smooth hL u) k = PeriodFourier.coefficient hL u k := by
  rw [coefficient_pullback, pullback_smooth hL u 0,
    PeriodFourier.coefficient_pullback hL u 0]
  rfl

/-- The actual normalized spatial mean of a rough period-L velocity. -/
def mean {L : ℝ} (hL : 0 < L) (u : Space hL) : Coefficient :=
  WithLp.toLp 2 (fun i => ∫ q, u i q ∂haar hL)

theorem mean_pullback {L : ℝ} (hL : 0 < L) (u : Space hL) :
    mean hL u = TorusFourier.mean (pullback hL u) := by
  ext i
  change (∫ q, u i q ∂haar hL) = ∫ q, pullback hL u i q
  rw [← integral_scale hL]
  exact integral_congr_ae (pullback_component_ae hL u i).symm

theorem mean_smooth_first {L : ℝ} (hL : 0 < L) (u : PeriodGeometry.Field L) :
    mean hL (smooth hL u) 0 = ((PeriodFourier.physicalMean hL u).1 : ℂ) := by
  rw [mean_pullback, pullback_smooth hL u 0, physicalMean_pullback]
  exact PhysicalMean.fourierMean_first 0 (PeriodGeometry.pullback hL u)
    (RealSmoothSobolev.smooth _) (RealSmoothSobolev.periodic _)

theorem mean_smooth_second {L : ℝ} (hL : 0 < L) (u : PeriodGeometry.Field L) :
    mean hL (smooth hL u) 1 = ((PeriodFourier.physicalMean hL u).2 : ℂ) := by
  rw [mean_pullback, pullback_smooth hL u 0, physicalMean_pullback]
  exact PhysicalMean.fourierMean_second 0 (PeriodGeometry.pullback hL u)
    (RealSmoothSobolev.smooth _) (RealSmoothSobolev.periodic _)

theorem mean_smooth_zero_iff {L : ℝ} (hL : 0 < L) (u : PeriodGeometry.Field L) :
    mean hL (smooth hL u) = 0 ↔ PeriodFourier.physicalMean hL u = 0 := by
  rw [mean_pullback, pullback_smooth hL u 0, physicalMean_pullback]
  exact (PhysicalMean.physicalMean_zero_iff 0 (PeriodGeometry.pullback hL u)
    (RealSmoothSobolev.smooth _) (RealSmoothSobolev.periodic _)).symm

theorem coefficient_zero {L : ℝ} (hL : 0 < L) (u : Space hL) :
    coefficient hL u 0 = mean hL u := by
  rw [coefficient_pullback, TorusFourier.fourier_zero_eq_mean, mean_pullback]

/-- Reality refers to almost every point of the actual period-L quotient. -/
def IsReal {L : ℝ} (hL : 0 < L) (u : Space hL) : Prop :=
  ∀ i : Fin 2, ∀ᵐ q ∂haar hL, conj (u i q) = u i q

theorem isReal_pullback_iff {L : ℝ} (hL : 0 < L) (u : Space hL) :
    TorusReal.IsReal (pullback hL u) ↔ IsReal hL u := by
  constructor
  · intro hu i
    filter_upwards [(inverse_measurePreserving hL).quasiMeasurePreserving.ae (hu i),
      (inverse_measurePreserving hL).quasiMeasurePreserving.ae
        (pullback_component_ae hL u i)] with q hr hc
    have he : pullback hL u i ((torusScale hL).symm q) = u i q := by
      simpa only [(torusScale hL).apply_symm_apply] using hc
    rwa [he] at hr
  · intro hu i
    filter_upwards [(torusScale_measurePreserving hL).quasiMeasurePreserving.ae (hu i),
      pullback_component_ae hL u i] with q hr hc
    rwa [hc]

/-- A real amplitude factor preserves the actual unit-torus reality condition. -/
theorem unit_isReal_smul (c : ℝ) {u : TorusFourier.TorusL2}
    (hu : TorusReal.IsReal u) : TorusReal.IsReal (c • u) := by
  intro i
  have hc : (fun q : TorusFourier.Torus => (c • u) i q) =ᵐ[volume]
      (fun q => c • u i q) := Lp.coeFn_smul c (u i)
  filter_upwards [hc, hu i] with q hq hr
  simp only [hq, Complex.real_smul, map_mul, Complex.conj_ofReal, hr]

theorem scalar_norm_sq_integral {L : ℝ} (hL : 0 < L) (u : ScalarL2 hL) :
    ‖u‖ ^ 2 = ∫ q, ‖u q‖ ^ 2 ∂haar hL := by
  rw [← (scalarPullbackMap hL).norm_map u, TorusFourier.scalar_norm_sq_integral,
    ← integral_scale hL]
  apply integral_congr_ae
  filter_upwards [scalarPullbackMap_ae hL u] with q hq
  rw [hq]

/-- The norm is exactly the Euclidean component L2 norm for actual Haar integration. -/
theorem norm_sq_component_integrals {L : ℝ} (hL : 0 < L) (u : Space hL) :
    ‖u‖ ^ 2 = ∑ i : Fin 2, ∫ q, ‖u i q‖ ^ 2 ∂haar hL := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [scalar_norm_sq_integral]

end FlowAnalysis.PeriodL2
