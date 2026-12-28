module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalTranslatedVortexAvailability
public import FlowAnalysis.PhysicalTranslatedInteractions

@[expose] public section

/-!
# Local universality for the actual seven physical actuators

The nonlinear return proves translated-vortex availability. Stationarity,
the actual quadratic pulse, the concentrating lens calculation and closed
subspace separation then give every projected zero-integral local test as
an available increment for the same fixed seven-actuator system.

No translated-vortex, interaction, density, replacement, or hydrodynamic
limit premise is assumed. Standard smooth solution data and the compatible
continuous free endpoint map are explicit parameters.
-/

noncomputable section

namespace FlowAnalysis.PhysicalLocalUniversality

open Set MeasureTheory RealSmoothSobolev TorusSobolev
open PhysicalSevenActuators

abbrev Plane := ℝ × ℝ

/-- Every projected local test with zero physical integral is available
using the fixed seven profiles. The nonstandard control and density
premises of the conditional local-density bridge are proved. -/
theorem available_local_zero_integral {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (f : DistributionVortex.VectorTests (Metric.ball (0 : Plane) (a / 2)))
    (hzero : (∫ p, DistributionVortex.vectorField f p) = 0) :
    (system C m ha hR).Available
      (SobolevLocalForcing.forcing m (Metric.ball (0 : Plane) (a / 2)) f) :=
  PhysicalTranslatedInteractions.seven_available_local_zero_integral
    C m hν ha hR hRa hsmall Φ hΦ (fun t ht => hcontinuous t ht.le)
    (PhysicalTranslatedVortexAvailability.available_center_ball C D m hm hν
      ha hR hRa hsmall Φ hΦ hcontinuous hjoint) f hzero

/-- The conclusion for an actual smooth compact planar physical force,
supported in the local radius-a/2 ball and of zero Lebesgue integral. -/
theorem available_smooth_zero_integral {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (f : Plane → Plane) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Metric.ball (0 : Plane) (a / 2))
    (hzero : (∫ p, f p) = 0) :
    (system C m ha hR).Available
      (SobolevLocalForcing.forcing m (Metric.ball (0 : Plane) (a / 2))
        (DistributionVortex.vectorTestOfSmoothCompact hf hc hfs)) :=
  available_local_zero_integral C D m hm hν ha hR hRa hsmall Φ hΦ
    hcontinuous hjoint _ hzero

/-- Literal bounded measurable seven-actuator controls implement every
scalar multiple of the projected local test in arbitrarily short time.
The force remains physically localized and has zero mean throughout. -/
theorem local_force_localized_controls {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (f : Plane → Plane) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Metric.ball (0 : Plane) (a / 2)) (hzero : (∫ p, f p) = 0)
    (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0)
    (amp ε τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ T : ℝ, 0 < T ∧ T < τ ∧ ∃ y : Sobolev (m : ℝ),
      ∃ w : PhysicalControlWords.Trajectory m ν (physicalSpace ha hR) T (realize m v) y,
        ∃ c : ℝ → Fin 7 → ℝ,
          PhysicalActuatorCoefficients.IsAdmissible T w.switches c ∧
            (∀ t, w.force t = ∑ i, c t i • actuator ha hR i) ∧
            (∀ t p, LocalTorusForcing.toTorus p ∉ ActuatorLocalization.localizationSet a →
              (w.force t : Plane → Plane) p = 0) ∧
            (∀ t, PhysicalMean.physicalMean (w.force t : Plane → Plane) = 0) ∧
            ‖y - (realize m v + amp •
              SobolevLocalForcing.forcing m (Metric.ball (0 : Plane) (a / 2))
                (DistributionVortex.vectorTestOfSmoothCompact hf hc hfs))‖ < ε := by
  have hvs := PhysicalPhaseSpace.realize_mem_smoothStates m v hv
  obtain ⟨T, hT, hTτ, y, hreach, hclose⟩ :=
    available_smooth_zero_integral C D m hm hν ha hR hRa hsmall Φ hΦ hcontinuous
      hjoint f hf hc hfs hzero (realize m v) hvs amp ε hε τ hτ
  obtain ⟨w, c, hcoef, hrec⟩ :=
    PhysicalActuatorCoefficients.reaches_exists_trajectory_coefficients m
      (actuator ha hR) hreach hvs
  refine ⟨T, hT, hTτ, y, w, c, hcoef, hrec, ?_, ?_, hclose⟩
  · intro t p hp
    exact physicalSpace_vanishes_outside ha hR (by linarith) (w.force t) (w.force_mem t) p hp
  · intro t
    exact physicalSpace_mean_zero ha hR (w.force t) (w.force_mem t)

end FlowAnalysis.PhysicalLocalUniversality
