module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusTensorDerivatives
public import FlowAnalysis.SobolevLocalForcing

@[expose] public section

/-!
# Physical weak divergence of the actual unit-torus Leray projection

The test gradients below are constructed from actual planar derivatives of
smooth quotient functions.  Their Fourier coefficients are computed by the
proved integration-by-parts theorem.  Hence the actual Leray projection
annihilates them.  Self-adjointness then gives the actual integral identity
for weak divergence, against every smooth scalar test on the unit torus.
The statement applies to genuine L² classes and does not assume a smooth
representative for the projected velocity.
-/

noncomputable section

namespace FlowAnalysis.TorusWeakDivergence

open MeasureTheory TorusFourier FourierLeray TorusSmooth TorusDerivatives
open scoped ENNReal ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def gradient (φ : SmoothScalar) : SmoothVector := fun i => derivative φ i

def gradientL2 (φ : SmoothScalar) : TorusL2 := vectorL2 (gradient φ)

theorem gradient_pullback (φ : SmoothScalar) (i : Fin 2) (p : TorusSmooth.Plane) :
    pullback (gradient φ i).val p =
      fderiv ℝ (pullback φ.val) p (DistributionAffine2D.coordinateDirection i) := rfl

theorem gradient_fourier (φ : SmoothScalar) (k : Frequency) :
    TorusFourier.fourier (gradientL2 φ) k =
      (2 * (Real.pi : ℂ) * Complex.I * UnitAddTorus.mFourierCoeff φ.val k) •
        frequencyVector k := by
  ext i
  rw [gradientL2, vectorL2_fourier_component]
  change UnitAddTorus.mFourierCoeff (derivative φ i).val k = _
  rw [mFourierCoeff_derivative]
  simp only [symbol, PiLp.smul_apply, frequencyVector_apply, smul_eq_mul]
  ring

/-- This is the actual projection of the actual gradient, not a supplied
annihilation rule for an abstract multiplier. -/
theorem leray_gradient (φ : SmoothScalar) : leray (gradientL2 φ) = 0 := by
  apply TorusFourier.fourier.injective
  ext k i
  rw [leray_coefficient, gradient_fourier, map_smul, multiplier_frequencyVector, smul_zero]
  simp

/-- The usual complex weak-divergence pairing.  Real tests are included by
complexification; the derivative in the integrand is an actual derivative. -/
def weakPairing (u : TorusL2) (φ : SmoothScalar) : ℂ :=
  ∑ i : Fin 2, ∫ q : Torus, conj ((derivative φ i).val q) * u i q

theorem integrable_weakPairing_component (u : TorusL2) (φ : SmoothScalar) (i : Fin 2) :
    Integrable (fun q : Torus => conj ((derivative φ i).val q) * u i q) := by
  have h := L2.integrable_inner (𝕜 := ℂ) (gradientL2 φ i) (u i)
  apply h.congr
  filter_upwards [ofContinuous_component_ae (vectorContinuous (gradient φ)) i] with q hq
  simp only [RCLike.inner_apply, gradientL2, vectorL2, hq,
    vectorContinuous_apply, gradient, mul_comm]

theorem weakPairing_eq_inner (u : TorusL2) (φ : SmoothScalar) :
    weakPairing u φ = inner ℂ (gradientL2 φ) u := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ofContinuous_component_ae (vectorContinuous (gradient φ)) i] with q hq
  simp only [RCLike.inner_apply, gradientL2, vectorL2, hq,
    vectorContinuous_apply, gradient, mul_comm]

/-- Physical weak solenoidality, formulated entirely with actual integrals
against all actual smooth scalar tests on the unit torus. -/
def IsWeaklySolenoidal (u : TorusL2) : Prop := ∀ φ : SmoothScalar, weakPairing u φ = 0

theorem leray_isWeaklySolenoidal (u : TorusL2) : IsWeaklySolenoidal (leray u) := by
  intro φ
  rw [weakPairing_eq_inner, ← leray_self_adjoint, leray_gradient, inner_zero_left]

theorem leray_integral_weak_divergence (u : TorusL2) (φ : SmoothScalar) :
    (∑ i : Fin 2, ∫ q : Torus, conj ((derivative φ i).val q) * leray u i q) = 0 :=
  leray_isWeaklySolenoidal u φ

theorem isWeaklySolenoidal_of_leray_eq_self {u : TorusL2} (hu : leray u = u) :
    IsWeaklySolenoidal u := by
  simpa only [hu] using leray_isWeaklySolenoidal u

theorem isWeaklySolenoidal_of_fourier_divergence {u : TorusL2}
    (hu : ∀ k, frequencyDivergence k (TorusFourier.fourier u k) = 0) :
    IsWeaklySolenoidal u :=
  isWeaklySolenoidal_of_leray_eq_self ((leray_eq_self_iff u).mpr hu)

theorem local_forcing_isWeaklySolenoidal (O : Set TorusSmooth.Plane)
    (v : DistributionVortex.VectorTests O) :
    IsWeaklySolenoidal (LocalTorusForcing.forcing O v) :=
  leray_isWeaklySolenoidal (TorusFourier.ofContinuous (LocalTorusForcing.continuousVector O v))

theorem local_forcing_integral_weak_divergence (O : Set TorusSmooth.Plane)
    (v : DistributionVortex.VectorTests O) (φ : SmoothScalar) :
    (∑ i : Fin 2, ∫ q : Torus,
      conj ((derivative φ i).val q) * LocalTorusForcing.forcing O v i q) = 0 :=
  local_forcing_isWeaklySolenoidal O v φ

theorem projectedDivergence_isWeaklySolenoidal (S : TorusTensorDerivatives.SmoothTensor) :
    IsWeaklySolenoidal (TorusTensorDerivatives.projectedDivergence S) :=
  leray_isWeaklySolenoidal (TorusTensorDerivatives.divergenceL2 S)

theorem sobolev_local_forcing_isWeaklySolenoidal (m : ℕ) (O : Set TorusSmooth.Plane)
    (v : DistributionVortex.VectorTests O) :
    IsWeaklySolenoidal (SobolevLocalForcing.forcing m O v).val := by
  rw [SobolevLocalForcing.forcing_underlying]
  exact local_forcing_isWeaklySolenoidal O v

theorem sobolev_local_forcing_integral_weak_divergence (m : ℕ) (O : Set TorusSmooth.Plane)
    (v : DistributionVortex.VectorTests O) (φ : SmoothScalar) :
    (∑ i : Fin 2, ∫ q : Torus,
      conj ((derivative φ i).val q) * (SobolevLocalForcing.forcing m O v).val i q) = 0 :=
  sobolev_local_forcing_isWeaklySolenoidal m O v φ

end FlowAnalysis.TorusWeakDivergence
