module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodL2
public import FlowAnalysis.PeriodDifferential
public import FlowAnalysis.WeakSolenoidalCharacterization

@[expose] public section

/-!
# Physical weak divergence on the genuine period-L quotient torus

Tests range over every actual smooth scalar quotient function. Their
derivatives are identified with the derivatives of the planar lifts, and
the weak pairing is an actual Haar integral against arbitrary rough L2
classes. The quotient coordinate change transports this pairing with the
correct inverse-period factor. This proves, rather than defines, the
equivalence with unit-torus weak solenoidality and Fourier divergence.
-/

noncomputable section

namespace FlowAnalysis.PeriodWeakDivergence

open MeasureTheory PeriodGeometry PeriodFourier FourierLeray
open scoped ENNReal ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

/-- Every continuous period-L quotient function with an actual smooth planar lift. -/
abbrev SmoothScalar (L : ℝ) :=
  {f : C(PeriodGeometry.Torus L, ℂ) //
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => f (PeriodGeometry.toTorus L p))}

/-- Amplitude-free scalar test pullback along the quotient coordinate map. -/
def testPullback {L : ℝ} (hL : 0 < L) (φ : SmoothScalar L) : TorusSmooth.SmoothScalar :=
  ⟨φ.val.comp ⟨torusScale hL, (torusScale hL).continuous⟩, by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Plane => φ.val (torusScale hL (LocalTorusForcing.toTorus p)))
    simp only [torusScale_toTorus]
    exact φ.property.comp (contDiff_const.fun_smul contDiff_id)⟩

/-- Every unit-torus smooth scalar test defines a genuine period-L smooth test. -/
def testPushforward {L : ℝ} (hL : 0 < L)
    (φ : TorusSmooth.SmoothScalar) : SmoothScalar L :=
  ⟨φ.val.comp ⟨(torusScale hL).symm, (torusScale hL).symm.continuous⟩, by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Plane => φ.val ((torusScale hL).symm (PeriodGeometry.toTorus L p)))
    simp only [torusScale_symm_toTorus]
    exact φ.property.comp (contDiff_const.fun_smul contDiff_id)⟩

@[simp] theorem testPullback_apply {L : ℝ} (hL : 0 < L)
    (φ : SmoothScalar L) (q : TorusFourier.Torus) :
    (testPullback hL φ).val q = φ.val (torusScale hL q) := rfl

@[simp] theorem testPushforward_apply {L : ℝ} (hL : 0 < L)
    (φ : TorusSmooth.SmoothScalar) (q : PeriodGeometry.Torus L) :
    (testPushforward hL φ).val q = φ.val ((torusScale hL).symm q) := rfl

@[simp] theorem testPullback_pushforward {L : ℝ} (hL : 0 < L)
    (φ : TorusSmooth.SmoothScalar) :
    testPullback hL (testPushforward hL φ) = φ := by
  apply Subtype.ext
  ext q
  simp only [testPullback_apply, testPushforward_apply, (torusScale hL).symm_apply_apply]

@[simp] theorem testPushforward_pullback {L : ℝ} (hL : 0 < L)
    (φ : SmoothScalar L) :
    testPushforward hL (testPullback hL φ) = φ := by
  apply Subtype.ext
  ext q
  simp only [testPullback_apply, testPushforward_apply, (torusScale hL).apply_symm_apply]

/-- The physical derivative, with the inverse-period factor from the chain rule. -/
def derivative {L : ℝ} (hL : 0 < L) (φ : SmoothScalar L) (i : Fin 2) :
    C(PeriodGeometry.Torus L, ℂ) :=
  (L⁻¹ : ℝ) • ((TorusSmooth.derivative (testPullback hL φ) i).val.comp
    ⟨(torusScale hL).symm, (torusScale hL).symm.continuous⟩)

theorem derivative_scale {L : ℝ} (hL : 0 < L) (φ : SmoothScalar L)
    (i : Fin 2) (q : TorusFourier.Torus) :
    derivative hL φ i (torusScale hL q) =
      ((L⁻¹ : ℝ) : ℂ) * (TorusSmooth.derivative (testPullback hL φ) i).val q := by
  change (L⁻¹ : ℝ) • (TorusSmooth.derivative (testPullback hL φ) i).val
    ((torusScale hL).symm (torusScale hL q)) = _
  rw [(torusScale hL).symm_apply_apply, Complex.real_smul]

/-- The derivative above is the actual Fréchet derivative of the physical lift. -/
theorem derivative_toTorus {L : ℝ} (hL : 0 < L) (φ : SmoothScalar L)
    (i : Fin 2) (p : Plane) :
    derivative hL φ i (PeriodGeometry.toTorus L p) =
      fderiv ℝ (fun x : Plane => φ.val (PeriodGeometry.toTorus L x)) p
        (DistributionAffine2D.coordinateDirection i) := by
  let ψ := testPullback hL φ
  have he : (fun x : Plane => φ.val (PeriodGeometry.toTorus L x)) =
      fun x => TorusSmooth.pullback ψ.val (L⁻¹ • x) := by
    funext x
    change φ.val (PeriodGeometry.toTorus L x) =
      φ.val (torusScale hL (LocalTorusForcing.toTorus (L⁻¹ • x)))
    rw [torusScale_toTorus, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hd := PeriodDifferential.fderiv_scale_apply
    (ψ.property.differentiable (by simp)) L⁻¹ 1 p
      (DistributionAffine2D.coordinateDirection i)
  simp only [one_smul, one_mul] at hd
  rw [he, hd]
  change L⁻¹ • (TorusSmooth.derivative ψ i).val
      ((torusScale hL).symm (PeriodGeometry.toTorus L p)) = _
  rw [torusScale_symm_toTorus]
  rfl

/-- Actual normalized Haar weak-divergence pairing for a rough physical field. -/
def weakPairing {L : ℝ} (hL : 0 < L) (u : PeriodL2.Space hL)
    (φ : SmoothScalar L) : ℂ :=
  ∑ i : Fin 2, ∫ q, conj (derivative hL φ i q) * u i q ∂haar hL

theorem integrable_weakPairing_component {L : ℝ} (hL : 0 < L)
    (u : PeriodL2.Space hL) (φ : SmoothScalar L) (i : Fin 2) :
    Integrable (fun q => conj (derivative hL φ i q) * u i q) (haar hL) := by
  let : Fact (0 < L) := ⟨hL⟩
  have h := L2.integrable_inner (𝕜 := ℂ)
    ((derivative hL φ i).toLp 2 (haar hL) ℂ) (u i)
  apply h.congr
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haar hL)
    (derivative hL φ i)] with q hq
  simp only [RCLike.inner_apply, hq, mul_comm]

theorem weakPairing_pullback {L : ℝ} (hL : 0 < L)
    (u : PeriodL2.Space hL) (φ : SmoothScalar L) :
    weakPairing hL u φ = ((L⁻¹ : ℝ) : ℂ) *
      TorusWeakDivergence.weakPairing (PeriodL2.pullback hL u) (testPullback hL φ) := by
  unfold weakPairing TorusWeakDivergence.weakPairing
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← integral_scale hL, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [PeriodL2.pullback_component_ae hL u i] with q hq
  rw [derivative_scale, map_mul, Complex.conj_ofReal, hq]
  ring

/-- Physical weak solenoidality against every actual smooth period-L scalar test. -/
def IsWeaklySolenoidal {L : ℝ} (hL : 0 < L) (u : PeriodL2.Space hL) : Prop :=
  ∀ φ : SmoothScalar L, weakPairing hL u φ = 0

theorem isWeaklySolenoidal_pullback_iff {L : ℝ} (hL : 0 < L) (u : PeriodL2.Space hL) :
    TorusWeakDivergence.IsWeaklySolenoidal (PeriodL2.pullback hL u) ↔
      IsWeaklySolenoidal hL u := by
  constructor
  · intro hu φ
    rw [weakPairing_pullback, hu, mul_zero]
  · intro hu φ
    have h := hu (testPushforward hL φ)
    rw [weakPairing_pullback, testPullback_pushforward] at h
    have hL' : ((L⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero hL.ne'
    exact (mul_eq_zero.mp h).resolve_left hL'

theorem isWeaklySolenoidal_iff_fourier {L : ℝ} (hL : 0 < L) (u : PeriodL2.Space hL) :
    IsWeaklySolenoidal hL u ↔
      ∀ k, frequencyDivergence k (PeriodL2.coefficient hL u k) = 0 := by
  rw [← isWeaklySolenoidal_pullback_iff,
    WeakSolenoidalCharacterization.isWeaklySolenoidal_iff_fourier_divergence]
  simp only [PeriodL2.coefficient_pullback]

theorem isWeaklySolenoidal_iff_leray_pullback {L : ℝ} (hL : 0 < L)
    (u : PeriodL2.Space hL) :
    IsWeaklySolenoidal hL u ↔
      TorusFourier.leray (PeriodL2.pullback hL u) = PeriodL2.pullback hL u := by
  rw [← isWeaklySolenoidal_pullback_iff,
    WeakSolenoidalCharacterization.isWeaklySolenoidal_iff_leray_eq_self]

/-- A real amplitude factor preserves actual weak solenoidality on the unit torus. -/
theorem unit_isWeaklySolenoidal_smul (c : ℝ) {u : TorusFourier.TorusL2}
    (hu : TorusWeakDivergence.IsWeaklySolenoidal u) :
    TorusWeakDivergence.IsWeaklySolenoidal (c • u) := by
  apply TorusWeakDivergence.isWeaklySolenoidal_of_leray_eq_self
  calc
    TorusFourier.leray (c • u) = c • TorusFourier.leray u :=
      (TorusFourier.leray.restrictScalars ℝ).map_smul c u
    _ = c • u := congrArg (fun v : TorusFourier.TorusL2 => c • v)
      ((WeakSolenoidalCharacterization.isWeaklySolenoidal_iff_leray_eq_self u).mp hu)

end FlowAnalysis.PeriodWeakDivergence
