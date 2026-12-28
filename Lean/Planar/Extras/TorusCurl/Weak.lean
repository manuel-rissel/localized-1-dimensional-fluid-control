module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Extras.TorusCurl.Modes

/-! # Distributional curl and the velocity mean

Apply scalar Parseval separately to the two derivatives of a physical
test. This needs no regularity of either L² class beyond the identity of
the curl coefficients. The constant part of a velocity is identified
as a function, including the almost-everywhere assertion on the quotient.
-/

@[expose] public noncomputable section
namespace Planar.Extras.TorusCurl

open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open FourierLeray SobolevNorm TorusDerivatives VorticityFourier
open scoped Topology ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem pairing_series (u : L2) (i : Fin 2) (f : C(TorusFourier.Torus, ℂ)) :
    HasSum (fun k => conj (UnitAddTorus.mFourierCoeff f k) * modes u k i)
      (∫ x : TorusFourier.Torus, conj (f x) * PeriodL2.pullback period_pos u i x) := by
  have h := UnitAddTorus.hasSum_prod_mFourierCoeff (f.toLp 2 volume ℂ)
    (PeriodL2.pullback period_pos u i)
  have he : (∫ x : TorusFourier.Torus,
      conj (f.toLp 2 volume ℂ x) * PeriodL2.pullback period_pos u i x) =
      ∫ x : TorusFourier.Torus, conj (f x) * PeriodL2.pullback period_pos u i x := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume f] with x hx
    rw [hx]
  simpa only [he, modes, TorusFourier.fourier_component, UnitAddTorus.mFourierCoeff_toLp] using h

private theorem unit_weak {u w : L2} (h : CurlModes u w) (ψ : TorusSmooth.SmoothScalar) :
    (∫ q : TorusFourier.Torus, conj (ψ.val q) * PeriodL2.pullback period_pos w 0 q) =
      (period : ℂ)⁻¹ *
        ((∫ q : TorusFourier.Torus, conj ((TorusSmooth.derivative ψ 1).val q) *
          PeriodL2.pullback period_pos u 0 q) -
        (∫ q : TorusFourier.Torus, conj ((TorusSmooth.derivative ψ 0).val q) *
          PeriodL2.pullback period_pos u 1 q)) := by
  have hs := ((pairing_series u 0 (TorusSmooth.derivative ψ 1).val).sub
    (pairing_series u 1 (TorusSmooth.derivative ψ 0).val)).mul_left (period : ℂ)⁻¹
  apply (pairing_series w 0 ψ.val).unique
  refine hs.congr_fun ?_
  intro k
  simp only [mFourierCoeff_derivative, h k, PiLp.smul_apply, curlMultiplier_apply_zero,
    smul_eq_mul, symbol, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  ring

private theorem scale_derivative (u : L2) (φ : PeriodWeakDivergence.SmoothScalar period)
    (i j : Fin 2) :
    (∫ q : Torus, conj (fderiv ℝ (fun x : Plane => φ.val (toTorus x))
      (representative q) (direction j)) * u i q ∂haar) =
      (period : ℂ)⁻¹ * (∫ q : TorusFourier.Torus,
        conj ((TorusSmooth.derivative (PeriodWeakDivergence.testPullback period_pos φ) j).val q) *
          PeriodL2.pullback period_pos u i q) := by
  simp_rw [← physical_derivative φ j]
  change (∫ q, conj (PeriodWeakDivergence.derivative period_pos φ j q) *
    u i q ∂PeriodFourier.haar period_pos) = _
  rw [← PeriodFourier.integral_scale period_pos, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [PeriodL2.pullback_component_ae period_pos u i] with q hq
  rw [PeriodWeakDivergence.derivative_scale, map_mul, Complex.conj_ofReal,
    Complex.ofReal_inv, hq, mul_assoc]
  rfl

theorem weak_of_modes {u w : L2} (h : CurlModes u w) (φ : C(Torus, ℂ))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => φ (toTorus x))) :
    (∫ q : Torus, conj (φ q) * w 0 q ∂haar) =
      (∫ q : Torus, conj (fderiv ℝ (fun x : Plane => φ (toTorus x))
        (representative q) (direction 1)) * u 0 q ∂haar) -
      (∫ q : Torus, conj (fderiv ℝ (fun x : Plane => φ (toTorus x))
        (representative q) (direction 0)) * u 1 q ∂haar) := by
  let ψ : PeriodWeakDivergence.SmoothScalar period := ⟨φ, hφ⟩
  let χ := PeriodWeakDivergence.testPullback period_pos ψ
  have he : (∫ q : Torus, conj (φ q) * w 0 q ∂haar) =
      ∫ q : TorusFourier.Torus, conj (χ.val q) * PeriodL2.pullback period_pos w 0 q := by
    change (∫ q, conj (φ q) * w 0 q ∂PeriodFourier.haar period_pos) = _
    rw [← PeriodFourier.integral_scale period_pos]
    apply integral_congr_ae
    filter_upwards [PeriodL2.pullback_component_ae period_pos w 0] with q hq
    rw [hq]
    rfl
  exact he.trans ((unit_weak h χ).trans ((mul_sub _ _ _).trans
    (congrArg₂ (· - ·) (scale_derivative u ψ 0 1).symm (scale_derivative u ψ 1 0).symm)))

theorem isCurl_iff (u w : L2) : IsCurl u w ↔ Scalar0 w ∧ CurlModes u w := by
  constructor
  · intro h
    exact ⟨h.1, (curl_modes_iff h.1.2.1).mpr h.2.1⟩
  · rintro ⟨hw, h⟩
    exact ⟨hw, (curl_modes_iff hw.2.1).mp h, weak_of_modes h⟩

theorem existsUnique_curl {u : L2} (hu : Velocity u) (hs : MemHs 1 u) :
    ∃! w, IsCurl u w := by
  obtain ⟨w, hw, hm⟩ := exists_curl_modes hu.1 hs
  refine ⟨w, (isCurl_iff _ _).mpr ⟨hw, hm⟩, ?_⟩
  intro v hv
  exact modes_ext fun k => (((isCurl_iff _ _).mp hv).2 k).trans (hm k).symm

/-- The velocity decomposition at every nonzero frequency fixes the
actual spatial representative up to the constant Haar mean. -/
private theorem velocity_ae {u v : L2}
    (h : ∀ k, modes v k = if k = 0 then 0 else modes u k) (i : Fin 2) :
    ∀ᵐ q ∂haar, u i q = mean u i + v i q := by
  let f := (PeriodicInverseLaplacian.constantScalar (mean u i)).val
  let z := f.toLp 2 volume ℂ
  have he : PeriodL2.pullback period_pos u i = z + PeriodL2.pullback period_pos v i := by
    apply (UnitAddTorus.mFourierBasis (d := Fin 2)).repr.injective
    rw [map_add]
    apply lp.ext
    funext k
    rw [lp.coeFn_add, Pi.add_apply, UnitAddTorus.mFourierBasis_repr,
      UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
    change UnitAddTorus.mFourierCoeff (PeriodL2.pullback period_pos u i) k =
      UnitAddTorus.mFourierCoeff (f.toLp 2 volume ℂ) k +
      UnitAddTorus.mFourierCoeff (PeriodL2.pullback period_pos v i) k
    rw [UnitAddTorus.mFourierCoeff_toLp, ← TorusFourier.fourier_component,
      ← TorusFourier.fourier_component, PeriodicInverseLaplacian.constantScalar_fourier]
    change modes u k i = _ + modes v k i
    rw [h]
    split_ifs with hk
    · subst k
      rw [mean_mode]
      simp
    · rw [zero_add]
  have ha : PeriodL2.scalarPushforwardMap period_pos z = u i - v i := by
    apply (PeriodL2.scalarPullback period_pos).injective
    erw [map_sub (PeriodL2.scalarPullback period_pos)]
    change PeriodL2.scalarPullbackMap period_pos (PeriodL2.scalarPushforwardMap period_pos z) =
      PeriodL2.pullback period_pos u i - PeriodL2.pullback period_pos v i
    rw [PeriodL2.scalarPullback_pushforward, he, add_sub_cancel_right]
  have hz := PeriodL2.scalarPushforwardMap_ae period_pos z
  rw [ha] at hz
  have hc : ∀ᵐ x : TorusFourier.Torus, z x = mean u i :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume f
  filter_upwards [hz, Lp.coeFn_sub (u i) (v i),
    (PeriodL2.inverse_measurePreserving period_pos).quasiMeasurePreserving.ae hc] with q hq hd hcq
  exact sub_eq_iff_eq_add.mp (hd.symm.trans (hq.trans hcq))

theorem reconstruct {u w : L2} (hu : Velocity u) (hw : IsCurl u w) :
    (mean u = 0 → K w = u) ∧ (∀ i, ∀ᵐ q ∂haar, u i q = mean u i + K w i q) := by
  have he := modes_K_curl hu.2 ((isCurl_iff _ _).mp hw).2
  refine ⟨fun hm => modes_ext ?_, velocity_ae he⟩
  intro k
  rw [he]
  split_ifs with hk
  · subst k
    exact ((mean_zero_iff u).mp hm).symm
  · rfl

end Planar.Extras.TorusCurl
