module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothFourierSynthesis
public import FlowAnalysis.TorusWeakDivergence
public import FlowAnalysis.TorusSobolev

@[expose] public section

/-!
# The weak divergence condition is exactly the actual Leray constraint

The weak condition is the existing integral pairing against every actual
smooth scalar test. A smooth single Fourier character is constructed using
the proved smooth synthesis theorem. Its actual gradient has one nonzero
Fourier coefficient. Testing against this gradient recovers every spectral
divergence coefficient, including the harmless zero frequency.

This proves the converse to the established weak solenoidality
of projected fields. The resulting equivalences concern actual L2 classes
and their genuine Sobolev realizations; no smooth representative of the
velocity is assumed.
-/

noncomputable section

namespace FlowAnalysis.WeakSolenoidalCharacterization

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev TorusSmooth
open TorusDerivatives TorusWeakDivergence SmoothFourierSynthesis
open scoped ENNReal ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem single_rapid (k : Frequency) (a : ℂ) : Rapid (Pi.single k a) := by
  classical
  intro js
  have h : (fun l : Frequency => ‖(js.map (symbol l)).prod * (Pi.single k a : Frequency → ℂ) l‖) =
      Pi.single k ‖(js.map (symbol k)).prod * a‖ := by
    funext l
    by_cases hl : l = k
    · subst l
      simp
    · simp [hl]
  rw [h]
  exact (hasSum_pi_single _ _).summable

/-- A genuine smooth scalar test with exactly one Fourier coefficient. -/
def characterTest (k : Frequency) : SmoothScalar :=
  smoothSeries (Pi.single k (1 : ℂ)) (single_rapid k 1)

theorem characterTest_fourier (k l : Frequency) :
    UnitAddTorus.mFourierCoeff (characterTest k).val l = (Pi.single k (1 : ℂ) : Frequency → ℂ) l :=
  smoothSeries_fourier _ _ _

theorem characterTest_gradient_fourier (k : Frequency) :
    fourier (gradientL2 (characterTest k)) =
      lp.single 2 k ((2 * (Real.pi : ℂ) * Complex.I) • frequencyVector k) := by
  classical
  apply lp.ext
  funext l
  rw [gradient_fourier, characterTest_fourier]
  by_cases hl : l = k
  · subst l
    simp
  · simp [lp.single_apply, hl]

/-- The usual weak integral tested against a character is its actual Fourier
divergence coefficient, times a fixed nonzero scalar. -/
theorem weakPairing_characterTest (u : TorusL2) (k : Frequency) :
    weakPairing u (characterTest k) =
      conj (2 * (Real.pi : ℂ) * Complex.I) * frequencyDivergence k (fourier u k) := by
  rw [weakPairing_eq_inner, ← fourier.inner_map_map,
    characterTest_gradient_fourier, lp.inner_single_left,
    inner_smul_left, inner_frequencyVector]

theorem fourier_divergence_of_isWeaklySolenoidal (u : TorusL2)
    (hu : IsWeaklySolenoidal u) (k : Frequency) :
    frequencyDivergence k (fourier u k) = 0 := by
  have h := hu (characterTest k)
  rw [weakPairing_characterTest] at h
  have hc : conj (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp only [map_ne_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  exact (mul_eq_zero.mp h).resolve_left hc

theorem isWeaklySolenoidal_iff_fourier_divergence (u : TorusL2) :
    IsWeaklySolenoidal u ↔ ∀ k, frequencyDivergence k (fourier u k) = 0 :=
  ⟨fourier_divergence_of_isWeaklySolenoidal u, isWeaklySolenoidal_of_fourier_divergence⟩

theorem isWeaklySolenoidal_iff_leray_eq_self (u : TorusL2) :
    IsWeaklySolenoidal u ↔ leray u = u := by
  rw [isWeaklySolenoidal_iff_fourier_divergence, leray_eq_self_iff]

theorem sobolev_projection_eq_self_iff (s : ℝ) (u : Sobolev s) :
    projection s u = u ↔ IsWeaklySolenoidal u.val := by
  rw [isWeaklySolenoidal_iff_leray_eq_self]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

set_option synthInstance.maxHeartbeats 100000 in
theorem isClosed_isWeaklySolenoidal : IsClosed {u : TorusL2 | IsWeaklySolenoidal u} := by
  simp_rw [isWeaklySolenoidal_iff_leray_eq_self]
  exact isClosed_eq leray.continuous continuous_id

theorem isClosed_sobolev_isWeaklySolenoidal (s : ℝ) :
    IsClosed {u : Sobolev s | IsWeaklySolenoidal u.val} := by
  simp_rw [← sobolev_projection_eq_self_iff]
  exact isClosed_eq (projection s).continuous continuous_id

end FlowAnalysis.WeakSolenoidalCharacterization
