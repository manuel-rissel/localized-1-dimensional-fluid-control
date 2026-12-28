module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalReturnLimit
public import FlowAnalysis.PhysicalSevenReplacement

@[expose] public section

/-!
# Actual availability of translated vortices from the seven physical actuators

First choose a positive small time using the proved endpoint limit of the
actual auxiliary forced solution. Then, with that time and physical force
fixed, apply exact-time replacement by the fixed seven actuators.
There is no uniform replacement assertion over the singular force family.

The dynamical parameters are the standard
constant-force and smooth time-dependent solution data, together with
continuity and identification of the free endpoint map. The hydrodynamic
limit, translated-vortex increment and force-space inclusion are conclusions
of the constructed return argument and its checked physical identities.
-/

noncomputable section

namespace FlowAnalysis.PhysicalTranslatedVortexAvailability

open Set Filter RealSmoothSobolev TorusSobolev PhysicalStress
open PhysicalSevenActuators PhysicalForcedReference
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- A translated centered vortex is an actual available increment for the
fixed seven physical profiles. The singular time is selected before
the fixed-reference replacement is invoked. -/
theorem available_centered {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (z : Plane) (hz : ‖z‖ + R < 2 * a) :
    (system C m ha hR).Available (CoreTransportSobolev.centeredSobolev m hR z) := by
  intro x hx amp ε hε τ hτ
  obtain ⟨v, hv, rfl⟩ := hx
  have hcore : 8 * a < 1 := by linarith
  have hlim := PhysicalReturnLimit.endpoint_tendsto D m (by omega) hν
    ha hcore hR amp z hz v hv
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ‖realize m ((PhysicalReturnForce.reference D v hv ha hR amp δ z).state δ) -
        (realize m v + amp • CoreTransportSobolev.centeredSobolev m hR z)‖ < ε / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hlim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
  have hsmalltime : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < τ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hτ)
  have hpositive : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδτ, hclose⟩ := (hpositive.and (hsmalltime.and hnear)).exists
  let ref := PhysicalReturnForce.reference D v hv ha hR amp δ z
  have hterminal : realize m (ref.state δ) ∈ PhysicalPhaseSpace.smoothStates m :=
    ref.state_mem_smoothStates m ⟨hδ.le, le_rfl⟩
  have hforce : ∀ t ∈ Icc (0 : ℝ) δ,
      projection (m : ℝ) (realize m (field ref.force t)) ∈
        FiniteActuators.extendedSpace m ha hR := by
    intro t _
    change projection (m : ℝ)
      (realize m (field (PhysicalReturnForce.family ha hR ν amp δ z) t)) ∈ _
    exact PhysicalReturnForce.projected_mem_extendedSpace m ha hR hsmall ν amp δ z t
  obtain ⟨y, hreach, herror⟩ := PhysicalSevenReplacement.exact_time_replacement
    C m hm hν ha hR hsmall ref hδ Φ hΦ hcontinuous
    (hjoint _ hterminal) hforce (ε / 2) (by positivity)
  have hstart : ref.state 0 = v :=
    PhysicalReturnForce.reference_initial D v hv ha hR amp δ z
  rw [hstart] at hreach
  refine ⟨δ, hδ, hδτ, y, hreach, ?_⟩
  calc
    ‖y - (realize m v + amp • CoreTransportSobolev.centeredSobolev m hR z)‖ ≤
        ‖y - realize m (ref.state δ)‖ +
          ‖realize m (ref.state δ) -
            (realize m v + amp • CoreTransportSobolev.centeredSobolev m hR z)‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle y (realize m (ref.state δ))
          (realize m v + amp • CoreTransportSobolev.centeredSobolev m hR z)
    _ < ε := by linarith

/-- The specified radii place every center in the radius-a ball
inside the admissible return core, with all geometric margins proved. -/
theorem available_center_ball {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x)) :
    ∀ z ∈ Metric.ball (0 : Plane) a,
      (system C m ha hR).Available (CoreTransportSobolev.centeredSobolev m hR z) := by
  intro z hz
  have hznorm : ‖z‖ < a := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  exact available_centered C D m hm hν ha hR hsmall Φ hΦ hcontinuous hjoint z (by linarith)

/-- A literal rapid controlled trajectory for the translated-vortex shift,
with bounded measurable coefficients in the same seven physical profiles.
Its force is localized before projection and has zero physical mean. -/
theorem translated_vortex_localized_controls {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (v : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    (amp ε τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ T : ℝ, 0 < T ∧ T < τ ∧ ∃ y : Sobolev (m : ℝ),
      ∃ w : PhysicalControlWords.Trajectory m ν (physicalSpace ha hR) T (realize m v) y,
        ∃ c : ℝ → Fin 7 → ℝ,
          PhysicalActuatorCoefficients.IsAdmissible T w.switches c ∧
            (∀ t, w.force t = ∑ i, c t i • actuator ha hR i) ∧
            (∀ t p, LocalTorusForcing.toTorus p ∉ ActuatorLocalization.localizationSet a →
              (w.force t : Plane → Plane) p = 0) ∧
            (∀ t, PhysicalMean.physicalMean (w.force t : Plane → Plane) = 0) ∧
            ‖y - (realize m v + amp • CoreTransportSobolev.centeredSobolev m hR z)‖ < ε := by
  have hvs := PhysicalPhaseSpace.realize_mem_smoothStates m v hv
  obtain ⟨T, hT, hTτ, y, hreach, hclose⟩ :=
    available_centered C D m hm hν ha hR hsmall Φ hΦ hcontinuous hjoint z hz
      (realize m v) hvs amp ε hε τ hτ
  obtain ⟨w, c, hc, hrec⟩ :=
    PhysicalActuatorCoefficients.reaches_exists_trajectory_coefficients m
      (actuator ha hR) hreach hvs
  refine ⟨T, hT, hTτ, y, w, c, hc, hrec, ?_, ?_, hclose⟩
  · have hRa : R ≤ 6 * a := by linarith [norm_nonneg z]
    intro t p hp
    exact physicalSpace_vanishes_outside ha hR hRa (w.force t) (w.force_mem t) p hp
  · intro t
    exact physicalSpace_mean_zero ha hR (w.force t) (w.force_mem t)

end FlowAnalysis.PhysicalTranslatedVortexAvailability
