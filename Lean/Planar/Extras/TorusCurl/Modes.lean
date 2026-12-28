module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Extras.TorusCurl.Interface
public import ControlFoundations.EnergyClass

/-! # Physical curl and inverse curl on the torus of period 2π

The pullback here only changes the spatial variable. One factor of the
period is therefore needed for inverse curl, and its reciprocal for curl.
All coefficients in the statements use probability Haar measure.
-/

@[expose] public noncomputable section
namespace Planar.Extras.TorusCurl

open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open FourierLeray SobolevNorm TorusDerivatives VorticityFourier VorticityHodge
open scoped Topology ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem period_ne : (period : ℂ) ≠ 0 := by exact_mod_cast period_pos.ne'

theorem modes_ext {u v : L2} (h : ∀ k, modes u k = modes v k) : u = v := by
  apply (PeriodL2.pullback period_pos).injective
  apply TorusFourier.fourier.injective
  exact lp.ext (funext h)

theorem mode_component (u : L2) (k : ℤ × ℤ) (i : Fin 2) :
    modes u (frequency k) i = coeff u k i := by
  rw [modes_apply, coefficient_eq]

theorem mean_mode (u : L2) (i : Fin 2) : modes u 0 i = mean u i := by
  erw [modes_apply, PeriodL2.coefficient_zero period_pos u]
  rfl

theorem mean_zero_iff (u : L2) : mean u = 0 ↔ modes u 0 = 0 := by
  constructor
  · intro h
    ext i
    rw [mean_mode, h]
    rfl
  · intro h
    funext i
    rw [← mean_mode, h]
    rfl

theorem slot_zero_iff (u : L2) (i : Fin 2) :
    u i = 0 ↔ ∀ k, modes u k i = 0 := by
  let f := (UnitAddTorus.mFourierBasis (d := Fin 2)).repr
  let P := PeriodL2.scalarPullback period_pos
  have he (k : Frequency) : modes u k i = f (P (u i)) k := rfl
  simp_rw [he]
  constructor
  · intro h k
    erw [h, map_zero P, map_zero f]
    rfl
  · intro h
    apply P.injective
    apply f.injective
    erw [map_zero P, map_zero f]
    exact lp.ext (funext h)

theorem real_iff (u : L2) :
    IsReal u ↔ ∀ k i, conj (modes u (-k) i) = modes u k i :=
  (PeriodL2.isReal_pullback_iff period_pos u).symm.trans
    (TorusReal.isReal_iff_fourier _)

theorem physical_derivative (φ : PeriodWeakDivergence.SmoothScalar period)
    (i : Fin 2) (q : Torus) :
    PeriodWeakDivergence.derivative period_pos φ i q =
      fderiv ℝ (fun x : Plane => φ.val (toTorus x)) (representative q) (direction i) := by
  have h := PeriodWeakDivergence.derivative_toTorus period_pos φ i (representative q)
  change PeriodWeakDivergence.derivative period_pos φ i (toTorus (representative q)) =
    fderiv ℝ (fun x : Plane => φ.val (toTorus x)) (representative q) (direction i) at h
  have he : toTorus (representative q) = q := by
    funext j
    fin_cases j <;> exact Quotient.out_eq _
  simpa only [he] using h

theorem divergence_modes {u : L2} (hu : IsWeaklySolenoidal u) (k : Frequency) :
    frequencyDivergence k (modes u k) = 0 := by
  rw [modes_apply]
  apply (PeriodWeakDivergence.isWeaklySolenoidal_iff_fourier period_pos u).mp _ k
  intro φ
  change (∑ i : Fin 2, ∫ q, conj (PeriodWeakDivergence.derivative period_pos φ i q) *
    u i q ∂haar) = 0
  simpa only [physical_derivative] using hu φ.val φ.property

/-- A bounded embedding of the physical L² classes into the order-zero
coordinate Sobolev space. The amplitude does not change here. -/
def input : L2 →L[ℂ] TorusSobolev.Sobolev 0 :=
  let A : L2 →ₗ[ℂ] PeriodRealSobolev.Space period_pos 0 :=
    { toFun := PeriodRealSobolev.ofL2 period_pos
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  (PeriodRealSobolev.coordinateIsometry period_pos 0).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.mkContinuous 1 (fun u => by
      change ‖PeriodRealSobolev.ofL2 period_pos u‖ ≤ (1 : ℝ) * ‖u‖
      rw [PeriodRealSobolev.norm_zero, one_mul]
      exact le_rfl))

/-- Biot–Savart on the physical torus. Defined on the entire ambient L²
space by ignoring the second component and the constant mode. -/
def K : L2 →L[ℝ] L2 :=
  ((PeriodL2.pullback period_pos).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((period : ℂ) • ((TorusSobolev.inclusion (0+1) (by norm_num)).comp
      ((biot 0 le_rfl).comp input)))).restrictScalars ℝ

theorem modes_K (w : L2) (k : Frequency) :
    modes (K w) k = (period : ℂ) • biotMultiplier k (modes w k) := by
  change TorusFourier.fourier (PeriodL2.pullback period_pos
    ((PeriodL2.pullback period_pos).symm ((period : ℂ) • (biot 0 le_rfl (input w)).val))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul,
    Pi.smul_apply, biot_fourier]
  rfl

theorem K_mean (w : L2) : mean (K w) = 0 := by
  rw [mean_zero_iff, modes_K, biotMultiplier_zero_frequency, smul_zero]

theorem K_velocity {w : L2} (hw : IsReal w) : Velocity (K w) := by
  constructor
  · have hr := (real_iff w).mp hw
    apply (real_iff _).mpr
    intro k i
    rw [modes_K, modes_K]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp only [PiLp.smul_apply, smul_eq_mul, biotMultiplier_apply_zero,
        biotMultiplier_apply_one, symbol, PeriodicInverseLaplacian.inverseSymbol_eq,
        TorusReal.squaredFrequency_neg, Pi.neg_apply, Int.cast_neg, map_mul, map_neg,
        Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat, hr] <;> ring
  · apply EnergyClass.registry_solenoidal
    apply (PeriodWeakDivergence.isWeaklySolenoidal_iff_fourier period_pos _).mpr
    intro k
    rw [← modes_apply, modes_K]
    have h : ∀ (c : ℂ) (v : Coefficient),
        frequencyDivergence k (c • v) = c * frequencyDivergence k v := by
      intro c v
      simp only [frequencyDivergence, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h, biotMultiplier_divergence, mul_zero]

/-- Fourier identity in the amplitude-free pullback coordinates. -/
def CurlModes (u w : L2) : Prop :=
  ∀ k, modes w k = (period : ℂ)⁻¹ • curlMultiplier k (modes u k)

theorem curl_modes_iff {u w : L2} (hw : w 1 = 0) :
    CurlModes u w ↔ ∀ k : ℤ × ℤ, coeff w k 0 =
      Complex.I * ((k.1 : ℂ) * coeff u k 1 - (k.2 : ℂ) * coeff u k 0) := by
  have he (k : ℤ × ℤ) :
      ((period : ℂ)⁻¹ • curlMultiplier (frequency k) (modes u (frequency k))) 0 =
        Complex.I * ((k.1 : ℂ) * coeff u k 1 - (k.2 : ℂ) * coeff u k 0) := by
    rw [PiLp.smul_apply, smul_eq_mul, curlMultiplier_apply_zero,
      mode_component, mode_component]
    change (period : ℂ)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * coeff u k 1 -
      2 * (Real.pi : ℂ) * Complex.I * (k.2 : ℂ) * coeff u k 0) = _
    rw [← div_eq_inv_mul, div_eq_iff period_ne, period]
    push_cast
    ring
  constructor
  · intro h k
    rw [← mode_component, h (frequency k), he]
  · intro h k
    obtain ⟨l, rfl⟩ := frequency.surjective k
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [he, mode_component, h]
    · rw [(slot_zero_iff w 1).mp hw, PiLp.smul_apply, curlMultiplier_apply_one, smul_zero]

theorem curl_K {w : L2} (hw : Scalar0 w) : CurlModes (K w) w := by
  intro k
  rw [modes_K, map_smul, inv_smul_smul₀ period_ne, curlMultiplier_biotMultiplier]
  by_cases hk : k = 0
  · subst k
    rw [(mean_zero_iff w).mp hw.2.2]
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [pair]
  ext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [pair_zero, ite_eq_right hk]
  · rw [pair_one, (slot_zero_iff w 1).mp hw.2.1]

theorem modes_K_curl {u w : L2} (hu : IsWeaklySolenoidal u) (hw : CurlModes u w)
    (k : Frequency) :
    modes (K w) k = if k = 0 then 0 else modes u k := by
  rw [modes_K, hw k, map_smul, smul_inv_smul₀ period_ne, biotMultiplier_curlMultiplier,
    (multiplier_eq_self_iff k _).mpr (divergence_modes hu k)]

theorem exists_curl_modes {u : L2} (hu : IsReal u) (hs : MemHs 1 u) :
    ∃ w, Scalar0 w ∧ CurlModes u w := by
  have h1 : TorusSobolev.HasOrder (0+1) (PeriodL2.pullback period_pos u) := by
    have h := (memHs_iff_subspace 1 u).mp hs
    change TorusSobolev.HasOrder ((1 : ℕ) : ℝ) (PeriodL2.pullback period_pos u) at h
    simpa only [Nat.cast_one, zero_add] using h
  let v : TorusSobolev.Sobolev (0+1) := ⟨_, h1⟩
  let w : L2 := (PeriodL2.pullback period_pos).symm
    ((period : ℂ)⁻¹ • (curl 0 le_rfl v).val)
  have h : CurlModes u w := by
    intro k
    unfold modes w
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      curl_fourier]
  refine ⟨w, ⟨(real_iff w).mpr ?_, (slot_zero_iff w 1).mpr ?_,
    (mean_zero_iff w).mpr ?_⟩, h⟩
  · have hr := (real_iff u).mp hu
    intro k i
    rw [h (-k), h k]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp only [PiLp.smul_apply, smul_eq_mul, curlMultiplier_apply_zero,
        curlMultiplier_apply_one, symbol, Pi.neg_apply, Int.cast_neg, map_mul, map_sub,
        map_neg, map_inv₀, Complex.conj_ofReal, Complex.conj_I, map_intCast,
        map_ofNat, hr, map_zero]
    ring
  · intro k
    rw [h k, PiLp.smul_apply, curlMultiplier_apply_one, smul_zero]
  · rw [h 0, curlMultiplier_zero_frequency, smul_zero]

end Planar.Extras.TorusCurl
