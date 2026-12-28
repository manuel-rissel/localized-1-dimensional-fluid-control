module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalGlobalReturn
public import FlowAnalysis.PhysicalPeriodicLocalUniversality
public import FlowAnalysis.PhysicalReferenceLimits

@[expose] public section

/-!
# Actual rapid same-mean connections by the fixed seven actuators

The global return geometry is constructed inside a fixed smaller quotient
chart contained in the local saturation region. Its actual localized
Euler, viscous and linear connection forces have zero physical mean.
The support-preserving lift and proved local universality make every
projected force value available for the fixed seven profiles.

The actual nonlinear reference endpoint limit selects one positive small
time. Replacement is then applied to that fixed reference, producing
genuine finite physical controlled arcs. The endpoint fields need not
have any spatial support restriction.

Standard solution data and the compatible continuous free endpoint map
remain explicit. The global geometry, linearized connection, nonlinear
limit, localized-force availability and replacement are all constructed.
-/

noncomputable section

namespace FlowAnalysis.PhysicalGlobalConnections

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open LocalTorusForcing TorusFourier PhysicalSevenActuators
open PhysicalForcedReference PhysicalControlReachability

abbrev Plane := ℝ × ℝ

/-- The characteristic geometry lies strictly inside the saturated chart.
This region is chosen from the actuator scale before either endpoint. -/
def controlRegion (a : ℝ) : Set Torus :=
  toTorus '' Metric.ball (0 : Plane) (a / 4)

theorem controlRegion_open (a : ℝ) : IsOpen (controlRegion a) :=
  PeriodicFlowTorus.toTorus_isOpenQuotientMap.isOpenMap _ Metric.isOpen_ball

theorem controlRegion_nonempty {a : ℝ} (ha : 0 < a) : (controlRegion a).Nonempty :=
  ⟨toTorus 0, 0, Metric.mem_ball_self (by positivity), rfl⟩

theorem controlRegion_subset_chart (a : ℝ) :
    controlRegion a ⊆ toTorus '' Metric.closedBall (0 : Plane) (a / 4) :=
  Set.image_mono Metric.ball_subset_closedBall

def geometry {a : ℝ} (ha : 0 < a) :
    ConstructedLinearConnection.Geometry (controlRegion a) :=
  ConstructedLinearConnection.geometryOfOpen (controlRegion_open a)
    (controlRegion_nonempty ha)

def endpoint (v : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    ConstructedLinearConnection.Endpoint :=
  ⟨v, smooth v, periodic v, hv⟩

@[simp] theorem endpointField_endpoint (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    PhysicalGlobalReturn.endpointField (endpoint v hv) = v := rfl

/-- Every pair of actual smooth solenoidal equal-mean states admits an
arbitrarily accurate connection in arbitrarily short positive time using
only the fixed seven physical actuator profiles. -/
theorem rapid_same_mean {ν : ℝ}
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
    (v₀ v₁ : SmoothField)
    (h₀ : ∀ p, divergence (v₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (v₁ : Plane → Plane) p = 0)
    (hmean : PhysicalMean.physicalMean (v₁ : Plane → Plane) =
      PhysicalMean.physicalMean (v₀ : Plane → Plane))
    (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ T : ℝ, 0 < T ∧ T < τ ∧ ∃ y : Sobolev (m : ℝ),
      Reaches m ν (physicalSpace ha hR) T (realize m v₀) y ∧
        ‖y - realize m v₁‖ < ε := by
  let d := geometry ha
  let u₀ := endpoint v₀ h₀
  let u₁ := endpoint v₁ h₁
  let refs := PhysicalGlobalReturn.reference D d u₀ u₁
  apply PhysicalReferenceLimits.rapid_replacement C.toFreeData m hm hν
    (physicalSpace ha hR) Φ hΦ hcontinuous hjoint refs v₀ (realize m v₁)
  · intro δ _
    exact PhysicalGlobalReturn.reference_initial D d u₀ u₁ δ
  · exact PhysicalGlobalReturn.endpoint_tendsto D d u₀ u₁ hmean m (by omega) hν
  · intro δ _ t _
    apply PhysicalPeriodicLocalUniversality.available_periodic_zero_mean
      C D m hm hν ha hR hRa hsmall (show 0 < a / 4 by positivity)
      (show a / 4 < a / 2 by linarith) Φ hΦ hcontinuous hjoint
      (field (refs δ).force t)
    · exact (PhysicalGlobalReturn.family_quotient_tsupport d u₀ u₁ ν δ t).trans
        (controlRegion_subset_chart a)
    · exact PhysicalGlobalReturn.family_physicalMean_zero d u₀ u₁ ν δ t
  · exact hε
  · exact hτ

/-- The same result in the actual smooth Sobolev phase space, with equality
of the genuine continuous Fourier momentum map. -/
theorem rapid_connection {ν : ℝ}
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
    (x y : Sobolev (m : ℝ))
    (hx : x ∈ PhysicalPhaseSpace.smoothStates m)
    (hy : y ∈ PhysicalPhaseSpace.smoothStates m)
    (hmean : PhysicalControlMomentum.momentum m x = PhysicalControlMomentum.momentum m y)
    (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ T : ℝ, 0 < T ∧ T < τ ∧ ∃ z : Sobolev (m : ℝ),
      (system C m ha hR).reaches T x z ∧ ‖z - y‖ < ε := by
  obtain ⟨v₀, h₀, rfl⟩ := hx
  obtain ⟨v₁, h₁, rfl⟩ := hy
  exact rapid_same_mean C D m hm hν ha hR hRa hsmall Φ hΦ hcontinuous hjoint
    v₀ v₁ h₀ h₁ (PhysicalControlMomentum.physicalMean_eq_of_momentum_eq
      m v₁ v₀ hmean.symm) ε τ hε hτ

/-- The rapid connection admits literal bounded measurable scalar controls
in the fixed seven localized profiles. No endpoint support condition is
imposed; localization is a property of the actual physical applied force. -/
theorem rapid_same_mean_localized_controls {ν : ℝ}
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
    (v₀ v₁ : SmoothField)
    (h₀ : ∀ p, divergence (v₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (v₁ : Plane → Plane) p = 0)
    (hmean : PhysicalMean.physicalMean (v₁ : Plane → Plane) =
      PhysicalMean.physicalMean (v₀ : Plane → Plane))
    (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ T : ℝ, 0 < T ∧ T < τ ∧ ∃ y : Sobolev (m : ℝ),
      ∃ w : PhysicalControlWords.Trajectory m ν (physicalSpace ha hR) T (realize m v₀) y,
        ∃ c : ℝ → Fin 7 → ℝ,
          PhysicalActuatorCoefficients.IsAdmissible T w.switches c ∧
            (∀ t, w.force t = ∑ i, c t i • actuator ha hR i) ∧
            (∀ t p, toTorus p ∉ ActuatorLocalization.localizationSet a →
              (w.force t : Plane → Plane) p = 0) ∧
            (∀ t, PhysicalMean.physicalMean (w.force t : Plane → Plane) = 0) ∧
            ‖y - realize m v₁‖ < ε := by
  obtain ⟨T, hT, hTτ, y, hreach, hclose⟩ :=
    rapid_same_mean C D m hm hν ha hR hRa hsmall Φ hΦ hcontinuous hjoint
      v₀ v₁ h₀ h₁ hmean ε τ hε hτ
  obtain ⟨w, c, hc, hrec⟩ :=
    PhysicalActuatorCoefficients.reaches_exists_trajectory_coefficients m
      (actuator ha hR) hreach (PhysicalPhaseSpace.realize_mem_smoothStates m v₀ h₀)
  refine ⟨T, hT, hTτ, y, w, c, hc, hrec, ?_, ?_, hclose⟩
  · intro t p hp
    exact physicalSpace_vanishes_outside ha hR (by linarith)
      (w.force t) (w.force_mem t) p hp
  · intro t
    exact physicalSpace_mean_zero ha hR (w.force t) (w.force_mem t)

end FlowAnalysis.PhysicalGlobalConnections
