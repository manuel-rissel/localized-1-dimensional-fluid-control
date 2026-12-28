module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierTranspose
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

/-!
# An actual torus L² Fourier transform and full-mean Leray projection

The torus is `(ℝ / ℤ)²`, with normalized Haar measure.  The velocity space
is the Euclidean product of the two genuine scalar `Lp` spaces; its elements
are pairs of almost-everywhere equivalence classes of measurable functions.
This is an explicit finite-component model of vector-valued L², not a space
defined to consist of Fourier sequences.

The scalar Fourier Hilbert basis in Mathlib and the proved component/frequency
transposition produce a surjective complex linear isometry.  All coefficient
formulas below are formulas for actual Bochner integrals.  Conjugating the
coefficient-space multiplier then constructs a bounded, self-adjoint,
full-mean Leray projection on this actual torus L² space.

The divergence characterization in this file is spectral.  Identification
with distributional divergence, and higher-order differential Sobolev norms,
are separate statements and are not assumed here.
-/

noncomputable section

namespace FlowAnalysis
namespace TorusFourier

open MeasureTheory FourierLeray
open scoped ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus := UnitAddTorus (Fin 2)
abbrev ScalarL2 := Lp ℂ 2 (volume : Measure Torus)
abbrev TorusL2 := PiLp 2 (fun _ : Fin 2 => ScalarL2)

/-- The actual Fourier transform of the two components, with frequencies bundled. -/
def fourier : TorusL2 ≃ₗᵢ[ℂ] FourierL2 :=
  (LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : Fin 2 => (UnitAddTorus.mFourierBasis (d := Fin 2)).repr)).trans
      FourierTranspose.equivalence

theorem fourier_component (u : TorusL2) (k : Frequency) (i : Fin 2) :
    fourier u k i = UnitAddTorus.mFourierCoeff (u i) k := by
  exact UnitAddTorus.mFourierBasis_repr (u i) k

/-- The coefficient map really is integration against the torus character. -/
theorem fourier_integral (u : TorusL2) (k : Frequency) (i : Fin 2) :
    fourier u k i = ∫ x : Torus, UnitAddTorus.mFourier (-k) x * u i x := by
  rw [fourier_component]
  rfl

/-- Parseval for the genuine L² norm, proved through the unitary transform. -/
theorem parseval (u : TorusL2) : ‖u‖ ^ 2 = ∑' k, ‖fourier u k‖ ^ 2 := by
  rw [← FourierTranspose.norm_sq_eq_tsum, fourier.norm_map]

/-- The two actual scalar L² norm squares are their integrals. -/
theorem scalar_norm_sq_integral (u : ScalarL2) :
    ‖u‖ ^ 2 = ∫ x : Torus, ‖u x‖ ^ 2 := by
  calc
    ‖u‖ ^ 2 = ‖UnitAddTorus.mFourierBasis.repr u‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map]
    _ = ∑' k, ‖UnitAddTorus.mFourierCoeff u k‖ ^ 2 := by
      rw [FourierTranspose.norm_sq_eq_tsum]
      simp_rw [UnitAddTorus.mFourierBasis_repr]
    _ = ∫ x : Torus, ‖u x‖ ^ 2 :=
      (UnitAddTorus.hasSum_sq_mFourierCoeff u).tsum_eq

theorem norm_sq_component_integrals (u : TorusL2) :
    ‖u‖ ^ 2 = ∑ i : Fin 2, ∫ x : Torus, ‖u i x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [scalar_norm_sq_integral]

/-- Fourier uniqueness is uniqueness of the actual almost-everywhere classes. -/
theorem eq_iff_coefficients (u v : TorusL2) :
    u = v ↔ ∀ k i, UnitAddTorus.mFourierCoeff (u i) k =
      UnitAddTorus.mFourierCoeff (v i) k := by
  constructor
  · rintro rfl k i
    rfl
  · intro h
    apply fourier.injective
    ext k i
    simpa only [fourier_component] using h k i

/-- Componentwise Bochner mean on the torus. -/
def mean (u : TorusL2) : Coefficient :=
  WithLp.toLp 2 (fun i => ∫ x : Torus, u i x)

theorem fourier_zero_eq_mean (u : TorusL2) : fourier u 0 = mean u := by
  ext i
  simp [fourier_integral, UnitAddTorus.mFourier_zero, mean]

/-- The full-mean projection on actual functions, transported by the proved unitary. -/
def leray : TorusL2 →L[ℂ] TorusL2 :=
  fourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (lerayL2.comp fourier.toContinuousLinearEquiv.toContinuousLinearMap)

theorem leray_apply (u : TorusL2) : leray u = fourier.symm (lerayL2 (fourier u)) := rfl

@[simp] theorem fourier_leray (u : TorusL2) :
    fourier (leray u) = lerayL2 (fourier u) := by
  rw [leray_apply, fourier.apply_symm_apply]

theorem leray_coefficient (u : TorusL2) (k : Frequency) :
    fourier (leray u) k = multiplier k (fourier u k) := by
  rw [fourier_leray, lerayL2_apply]

theorem leray_norm_le (u : TorusL2) : ‖leray u‖ ≤ ‖u‖ := by
  rw [leray_apply, fourier.symm.norm_map, ← fourier.norm_map u]
  exact lerayL2_norm_le _

theorem leray_opNorm_le : ‖leray‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa using leray_norm_le u

theorem leray_idempotent (u : TorusL2) : leray (leray u) = leray u := by
  apply fourier.injective
  simp only [fourier_leray, lerayL2_idempotent]

theorem leray_self_adjoint (u v : TorusL2) :
    inner ℂ (leray u) v = inner ℂ u (leray v) := by
  rw [← fourier.inner_map_map (leray u) v, ← fourier.inner_map_map u (leray v),
    fourier_leray, fourier_leray]
  exact lerayL2_self_adjoint _ _

theorem leray_preserves_mean (u : TorusL2) : mean (leray u) = mean u := by
  rw [← fourier_zero_eq_mean, ← fourier_zero_eq_mean, leray_coefficient,
    multiplier_zero_frequency]

theorem leray_eq_self_iff (u : TorusL2) :
    leray u = u ↔ ∀ k, frequencyDivergence k (fourier u k) = 0 := by
  rw [← fourier.injective.eq_iff, fourier_leray, lerayL2_eq_self_iff]

theorem leray_divergence (u : TorusL2) (k : Frequency) :
    frequencyDivergence k (fourier (leray u) k) = 0 := by
  rw [fourier_leray]
  exact lerayL2_divergence _ _

theorem leray_range :
    Set.range leray = {u : TorusL2 | ∀ k, frequencyDivergence k (fourier u k) = 0} := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact leray_divergence v
  · intro h
    exact ⟨u, (leray_eq_self_iff u).mpr h⟩

theorem solenoidal_isClosed :
    IsClosed {u : TorusL2 | ∀ k, frequencyDivergence k (fourier u k) = 0} :=
  FourierLeray.solenoidalL2_isClosed.preimage fourier.continuous

theorem leray_residual_orthogonal (u v : TorusL2) :
    inner ℂ (u - leray u) (leray v) = 0 := by
  rw [inner_sub_left, leray_self_adjoint, leray_idempotent, sub_self]

theorem leray_pythagoras (u : TorusL2) :
    ‖u‖ ^ 2 = ‖u - leray u‖ ^ 2 + ‖leray u‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (u - leray u) (leray u) (leray_residual_orthogonal u u)
  simpa only [sub_add_cancel, pow_two] using h

/-- A continuous vector field embedded in the two actual L² component spaces. -/
def ofContinuous (f : C(Torus, Coefficient)) : TorusL2 :=
  WithLp.toLp 2 (fun i =>
    (⟨fun x => f x i, (show Continuous (fun x : Torus => f x i) by fun_prop)⟩ : C(Torus, ℂ)).toLp
      2 volume ℂ)

theorem ofContinuous_component_ae (f : C(Torus, Coefficient)) (i : Fin 2) :
    (fun x : Torus => ofContinuous f i x) =ᵐ[volume] (fun x => f x i) := by
  exact (⟨fun x => f x i, (show Continuous (fun x : Torus => f x i) by fun_prop)⟩ :
    C(Torus, ℂ)).coeFn_toAEEqFun volume

theorem ofContinuous_fourier (f : C(Torus, Coefficient)) (k : Frequency) (i : Fin 2) :
    fourier (ofContinuous f) k i =
      ∫ x : Torus, UnitAddTorus.mFourier (-k) x * f x i := by
  rw [fourier_integral]
  apply integral_congr_ae
  filter_upwards [ofContinuous_component_ae f i] with x hx
  rw [hx]

theorem ofContinuous_mean (f : C(Torus, Coefficient)) (i : Fin 2) :
    mean (ofContinuous f) i = ∫ x : Torus, f x i := by
  exact integral_congr_ae (ofContinuous_component_ae f i)

/-- This proves that the component model has the expected vector L² integral norm. -/
theorem ofContinuous_norm_sq (f : C(Torus, Coefficient)) :
    ‖ofContinuous f‖ ^ 2 = ∫ x : Torus, ‖f x‖ ^ 2 := by
  rw [norm_sq_component_integrals]
  have hcomp (i : Fin 2) :
      (∫ x : Torus, ‖ofContinuous f i x‖ ^ 2) = ∫ x : Torus, ‖f x i‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ofContinuous_component_ae f i] with x hx
    rw [hx]
  simp_rw [hcomp, PiLp.norm_sq_eq_of_L2]
  rw [integral_finsetSum]
  intro i hi
  exact (((show Continuous (fun x : Torus => f x i) by fun_prop)).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end TorusFourier
end FlowAnalysis
