module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalEndpointReplacement

@[expose] public section

/-!
# Exact-time replacement with the fixed seven localized actuators

For an actual reference driven by a force whose projection lies in the
checked initial quadratic extension, availability is derived from the
fixed seven physical actuators. Exact-time replacement then produces
literal bounded measurable scalar controls in those original profiles.

The resulting force is physically localized and has zero spatial mean.
These are properties of the actual applied force, before projection.
This theorem replaces such a reference trajectory; it does not assert
that the initial quadratic extension alone reaches arbitrary targets.
-/

noncomputable section

namespace FlowAnalysis.PhysicalSevenReplacement

open Set RealSmoothSobolev TorusSobolev PhysicalForcedReference
open PhysicalControlReachability PhysicalControlWords PhysicalSevenActuators

/-- The projected extended forcing is available for the actual original
seven-actuator system, with no separate availability hypothesis. -/
theorem extended_force_available {ν T a R : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (m : ℕ) (hν : 0 ≤ ν) (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1)
    (v : Reference ν T)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hforce : ∀ t ∈ Icc (0 : ℝ) T,
      projection (m : ℝ) (realize m (field v.force t)) ∈
        FiniteActuators.extendedSpace m ha hR) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (reachability C.toFreeData m (physicalSpace ha hR)).Available
        (projection (m : ℝ) (realize m (field v.force t))) := by
  intro t ht
  exact extendedSpace_le_available C m hν ha hR hsmall Φ hΦ
    (fun s hs => hcontinuous s hs.le) (hforce t ht)

/-- Actual original-seven-actuator reachability at exactly the prescribed
terminal time, for any reference forced in the initial quadratic extension. -/
theorem exact_time_replacement {ν T a R : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1)
    (v : Reference ν T) (hT : 0 < T)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2)
      (0, realize m (v.state T)))
    (hforce : ∀ t ∈ Icc (0 : ℝ) T,
      projection (m : ℝ) (realize m (field v.force t)) ∈
        FiniteActuators.extendedSpace m ha hR)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      Reaches m ν (physicalSpace ha hR) T (realize m (v.state 0)) y ∧
        ‖y - realize m (v.state T)‖ < ε :=
  PhysicalEndpointReplacement.exact_time_replacement C.toFreeData m hm hν
    (physicalSpace ha hR) v hT Φ hΦ hcontinuous hjoint
    (extended_force_available C m hν ha hR hsmall v Φ hΦ hcontinuous hforce) ε hε

/-- Seven actual bounded measurable coefficient functions replace the
extended reference at exactly T. Their literal physical force vanishes
outside the fixed localization set and has zero spatial mean at every time. -/
theorem exact_time_localized_controls {ν T a R : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1) (hRa : R ≤ 6 * a)
    (v : Reference ν T) (hT : 0 < T)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2)
      (0, realize m (v.state T)))
    (hforce : ∀ t ∈ Icc (0 : ℝ) T,
      projection (m : ℝ) (realize m (field v.force t)) ∈
        FiniteActuators.extendedSpace m ha hR)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      ∃ w : Trajectory m ν (physicalSpace ha hR) T (realize m (v.state 0)) y,
        ∃ c : ℝ → Fin 7 → ℝ,
          PhysicalActuatorCoefficients.IsAdmissible T w.switches c ∧
            (∀ t, w.force t = ∑ i, c t i • actuator ha hR i) ∧
            (∀ t p, LocalTorusForcing.toTorus p ∉ ActuatorLocalization.localizationSet a →
              (w.force t : (ℝ × ℝ) → (ℝ × ℝ)) p = 0) ∧
            (∀ t, PhysicalMean.physicalMean (w.force t : (ℝ × ℝ) → (ℝ × ℝ)) = 0) ∧
            ‖y - realize m (v.state T)‖ < ε := by
  obtain ⟨y, w, c, hc, hrec, hclose⟩ :=
    PhysicalEndpointReplacement.exact_time_control_coefficients C.toFreeData m hm hν
      (actuator ha hR) v hT Φ hΦ hcontinuous hjoint
      (extended_force_available C m hν ha hR hsmall v Φ hΦ hcontinuous hforce) ε hε
  refine ⟨y, w, c, hc, hrec, ?_, ?_, hclose⟩
  · intro t p hp
    exact physicalSpace_vanishes_outside ha hR hRa (w.force t) (w.force_mem t) p hp
  · intro t
    exact physicalSpace_mean_zero ha hR (w.force t) (w.force_mem t)

end FlowAnalysis.PhysicalSevenReplacement
