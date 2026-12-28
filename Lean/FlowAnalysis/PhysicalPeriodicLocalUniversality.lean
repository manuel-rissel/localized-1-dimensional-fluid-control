module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalLocalUniversality
public import FlowAnalysis.LocalizedPeriodicLift
public import FlowAnalysis.PhysicalEndpointReplacement

@[expose] public section

/-!
# Actual periodic local forces and replacement by the fixed seven controls

A smooth periodic physical force with zero mean and quotient support in a
small origin chart is lifted to a genuine compact planar zero-integral test.
The lift is identified with the input in the actual Fourier Sobolev space,
including its Leray projection.  The local universality theorem therefore
gives availability for the original periodic force, without a local-test
representation or an availability assertion as an additional hypothesis.

Applying this result to every slice of an actual forced reference discharges
the forcing-availability premise of exact-time replacement.  The output has
literal bounded measurable coefficients in the same fixed seven spatial
profiles, with their established physical support and zero mean.  Standard
solution data and continuity of the compatible free endpoint map remain
explicit.  No arbitrary open-region or global assembly theorem is asserted.
-/

noncomputable section

namespace FlowAnalysis.PhysicalPeriodicLocalUniversality

open Set MeasureTheory RealSmoothSobolev TorusSobolev PhysicalSevenActuators
open DistributionVortex LocalTorusForcing Periodization PeriodicVortices
open PhysicalForcedReference PhysicalControlReachability PhysicalControlWords

abbrev Plane := ℝ × ℝ

/-- Exact equality of actual local-test forcing and the projected Sobolev
realization of its periodization. No divergence assumption is needed for
the input force: the same genuine projection occurs on both sides. -/
theorem forcing_eq_projection_realize (m : ℕ) {O : Set Plane}
    (g : Plane → Plane) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ O) (f : SmoothField)
    (hperiod : periodizeVector 1 g = (f : Plane → Plane)) :
    SobolevLocalForcing.forcing m O (vectorTestOfSmoothCompact hg hc hs) =
      projection (m : ℝ) (realize m f) := by
  have he : SobolevLocalForcing.smoothVector O (vectorTestOfSmoothCompact hg hc hs) =
      SobolevLens.ofPeriodicPlanar f (smooth f) (periodic f) := by
    funext i
    apply Subtype.ext
    ext q
    obtain ⟨p, rfl⟩ := toTorus_surjective q
    fin_cases i
    · change (periodize 1 (fun q => (g q).1) p : ℂ) = (((f : Plane → Plane) p).1 : ℂ)
      exact congrArg (fun v : Plane => (v.1 : ℂ)) (congrFun hperiod p)
    · change (periodize 1 (fun q => (g q).2) p : ℂ) = (((f : Plane → Plane) p).2 : ℂ)
      exact congrArg (fun v : Plane => (v.2 : ℂ)) (congrFun hperiod p)
  change projection (m : ℝ)
    (SobolevLocalForcing.unprojected m O (vectorTestOfSmoothCompact hg hc hs)) = _
  rw [SobolevLocalForcing.unprojected_eq_ofSmoothVector, he]
  rfl

/-- Every smooth zero-mean physical periodic force supported in the inner
quotient chart gives an available projected increment for the original
seven actuators. The compact planar lift and all its properties are proved. -/
theorem available_periodic_zero_mean {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R r : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1) (hr : 0 < r) (hra : r < a / 2)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (f : SmoothField)
    (hs : tsupport (PhysicalMean.quotient f (smooth f) (periodic f)) ⊆
      toTorus '' Metric.closedBall (0 : Plane) r)
    (hmean : PhysicalMean.physicalMean (f : Plane → Plane) = 0) :
    (system C m ha hR).Available (projection (m : ℝ) (realize m f)) := by
  let g := LocalizedPeriodicLift.liftVector hr hra (f : Plane → Plane)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    LocalizedPeriodicLift.liftVector_contDiff hr hra (smooth f)
  have hc : HasCompactSupport g :=
    LocalizedPeriodicLift.liftVector_hasCompactSupport hr hra f
  have hgs : tsupport g ⊆ Metric.ball (0 : Plane) (a / 2) :=
    LocalizedPeriodicLift.liftVector_tsupport_subset_ball hr hra f
  have houter : a / 2 < 1 / 2 := by linarith
  have hperiod : periodizeVector 1 g = (f : Plane → Plane) :=
    LocalizedPeriodicLift.periodize_liftVector hr hra houter f (smooth f) (periodic f) hs
  have hgmean : (∫ p, g p) = 0 :=
    (LocalizedPeriodicLift.integral_liftVector_eq_physicalMean
      hr hra houter f (smooth f) (periodic f) hs).trans hmean
  have havail := PhysicalLocalUniversality.available_smooth_zero_integral
    C D m hm hν ha hR hRa hsmall Φ hΦ hcontinuous hjoint g hg hc hgs hgmean
  rw [forcing_eq_projection_realize m g hg hc hgs f hperiod] at havail
  exact havail

/-- Availability is a consequence of the support and mean of the actual
physical reference force at each time, with no prescribed local-test family. -/
theorem reference_force_available {ν T : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R r : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1) (hr : 0 < r) (hra : r < a / 2)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (v : Reference ν T)
    (hs : ∀ t ∈ Icc (0 : ℝ) T,
      tsupport (PhysicalMean.quotient (field v.force t) (smooth _) (periodic _)) ⊆
        toTorus '' Metric.closedBall (0 : Plane) r)
    (hmean : ∀ t ∈ Icc (0 : ℝ) T,
      PhysicalMean.physicalMean (field v.force t : Plane → Plane) = 0) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (reachability C.toFreeData m (physicalSpace ha hR)).Available
        (projection (m : ℝ) (realize m (field v.force t))) := by
  intro t ht
  exact available_periodic_zero_mean C D m hm hν ha hR hRa hsmall hr hra
    Φ hΦ hcontinuous hjoint (field v.force t) (hs t ht) (hmean t ht)

/-- Replacement at the prescribed positive terminal time of any actual
smooth reference whose physical force meets the same chart and mean conditions. -/
theorem exact_time_replacement {ν T : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R r : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1) (hr : 0 < r) (hra : r < a / 2)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (v : Reference ν T) (hT : 0 < T)
    (hs : ∀ t ∈ Icc (0 : ℝ) T,
      tsupport (PhysicalMean.quotient (field v.force t) (smooth _) (periodic _)) ⊆
        toTorus '' Metric.closedBall (0 : Plane) r)
    (hmean : ∀ t ∈ Icc (0 : ℝ) T,
      PhysicalMean.physicalMean (field v.force t : Plane → Plane) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      Reaches m ν (physicalSpace ha hR) T (realize m (v.state 0)) y ∧
        ‖y - realize m (v.state T)‖ < ε :=
  PhysicalEndpointReplacement.exact_time_replacement C.toFreeData m hm hν
    (physicalSpace ha hR) v hT Φ hΦ hcontinuous
    (hjoint _ (v.state_mem_smoothStates m ⟨hT.le, le_rfl⟩))
    (reference_force_available C D m hm hν ha hR hRa hsmall hr hra
      Φ hΦ hcontinuous hjoint v hs hmean) ε hε

/-- The actual replacement uses bounded measurable coefficients in the
fixed seven profiles, at exactly the reference's terminal time. Both
localization and zero mean concern the applied physical force itself. -/
theorem exact_time_localized_controls {ν T : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R r : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1) (hr : 0 < r) (hra : r < a / 2)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (v : Reference ν T) (hT : 0 < T)
    (hs : ∀ t ∈ Icc (0 : ℝ) T,
      tsupport (PhysicalMean.quotient (field v.force t) (smooth _) (periodic _)) ⊆
        toTorus '' Metric.closedBall (0 : Plane) r)
    (hmean : ∀ t ∈ Icc (0 : ℝ) T,
      PhysicalMean.physicalMean (field v.force t : Plane → Plane) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      ∃ w : Trajectory m ν (physicalSpace ha hR) T (realize m (v.state 0)) y,
        ∃ c : ℝ → Fin 7 → ℝ,
          PhysicalActuatorCoefficients.IsAdmissible T w.switches c ∧
            (∀ t, w.force t = ∑ i, c t i • actuator ha hR i) ∧
            (∀ t p, toTorus p ∉ ActuatorLocalization.localizationSet a →
              (w.force t : Plane → Plane) p = 0) ∧
            (∀ t, PhysicalMean.physicalMean (w.force t : Plane → Plane) = 0) ∧
            ‖y - realize m (v.state T)‖ < ε := by
  obtain ⟨y, w, c, hc, hrec, hclose⟩ :=
    PhysicalEndpointReplacement.exact_time_control_coefficients C.toFreeData m hm hν
      (actuator ha hR) v hT Φ hΦ hcontinuous
      (hjoint _ (v.state_mem_smoothStates m ⟨hT.le, le_rfl⟩))
      (reference_force_available C D m hm hν ha hR hRa hsmall hr hra
        Φ hΦ hcontinuous hjoint v hs hmean) ε hε
  refine ⟨y, w, c, hc, hrec, ?_, ?_, hclose⟩
  · intro t p hp
    exact physicalSpace_vanishes_outside ha hR (by linarith)
      (w.force t) (w.force_mem t) p hp
  · intro t
    exact physicalSpace_mean_zero ha hR (w.force t) (w.force_mem t)

end FlowAnalysis.PhysicalPeriodicLocalUniversality
