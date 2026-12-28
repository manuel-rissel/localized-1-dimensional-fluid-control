module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TranslatedActuatorProfiles
public import FlowAnalysis.PhysicalNineControllability

@[expose] public section

/-!
# Prescribed-time control with the translated fixed physical profiles

Translate both endpoints back to the origin construction, apply the proved
seven- or nine-profile theorem, and translate its actual physical arcs
forward. The Sobolev translation is an exact isometry and the genuine
Navier--Stokes equation is covariant. No translated existence data,
continuity assertion, or control hypothesis is needed.

The chosen center and geometric scales occur in the fixed spatial profiles.
They are independent of viscosity, endpoints, terminal time and accuracy.
The same standard solution data are the only analytic inputs.
-/

noncomputable section

namespace FlowAnalysis.TranslatedControllability

open Set RealSmoothSobolev TorusSobolev PhysicalStress PhysicalTranslation
open PhysicalControlReachability PhysicalActuatorCoefficients

abbrev Plane := ℝ × ℝ

/-- Translating back the target makes the actual endpoint error exactly
equal to its error in the origin-centered construction. -/
theorem endpoint_error_translate (m : ℕ) (z : Plane)
    (y : Sobolev (m : ℝ)) (v : SmoothField) :
    ‖operator m z y - realize m v‖ =
      ‖y - realize m (PhysicalTranslation.translate (-z) v)‖ := by
  calc
    _ = ‖operator m z (y - realize m (PhysicalTranslation.translate (-z) v))‖ := by
      rw [map_sub, operator_realize, PhysicalTranslation.translate_neg_right]
    _ = _ := operator_norm m z _

/-- Same-mean controllability at the same prescribed time under translated
seven-profile forcing, with physical translation performed on actual arcs. -/
theorem seven_exact_time_same_mean {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1) (z : Plane)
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
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      Reaches m ν (physicalSpan (TranslatedActuatorProfiles.seven z ha hR))
        T (realize m v₀) y ∧ ‖y - realize m v₁‖ < ε := by
  have h₀' : ∀ p, divergence (PhysicalTranslation.translate (-z) v₀ : Plane → Plane) p = 0 := by
    intro p
    rw [PhysicalTranslation.translate_divergence]
    exact h₀ _
  have h₁' : ∀ p, divergence (PhysicalTranslation.translate (-z) v₁ : Plane → Plane) p = 0 := by
    intro p
    rw [PhysicalTranslation.translate_divergence]
    exact h₁ _
  have hmean' : PhysicalMean.physicalMean (PhysicalTranslation.translate (-z) v₁ : Plane → Plane) =
      PhysicalMean.physicalMean (PhysicalTranslation.translate (-z) v₀ : Plane → Plane) := by
    simpa only [PhysicalTranslation.translate_mean] using hmean
  obtain ⟨y, hy, hclose⟩ := PhysicalSevenControllability.exact_time_same_mean
    C D m hm hν ha hR hRa hsmall Φ hΦ hcontinuous hjoint
    (PhysicalTranslation.translate (-z) v₀) (PhysicalTranslation.translate (-z) v₁) h₀' h₁' hmean' T ε hT hε
  have hreach := PhysicalTranslatedControl.reaches_translate z hy
  rw [operator_realize, PhysicalTranslation.translate_neg_right,
    ← TranslatedActuatorProfiles.seven_space_eq] at hreach
  refine ⟨operator m z y, hreach, ?_⟩
  simpa only [endpoint_error_translate] using hclose

/-- Arbitrary-mean controllability under the translated nine-profile span.
The genuine translation preserves the actual duration and endpoint norm. -/
theorem nine_exact_time_arbitrary_mean {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1) (z : Plane)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (v₀ v₁ : SmoothField)
    (h₀ : ∀ p, divergence (v₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (v₁ : Plane → Plane) p = 0)
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      Reaches m ν (physicalSpan (TranslatedActuatorProfiles.nine z ha hR))
        T (realize m v₀) y ∧ ‖y - realize m v₁‖ < ε := by
  have h₀' : ∀ p, divergence (PhysicalTranslation.translate (-z) v₀ : Plane → Plane) p = 0 := by
    intro p
    rw [PhysicalTranslation.translate_divergence]
    exact h₀ _
  have h₁' : ∀ p, divergence (PhysicalTranslation.translate (-z) v₁ : Plane → Plane) p = 0 := by
    intro p
    rw [PhysicalTranslation.translate_divergence]
    exact h₁ _
  obtain ⟨y, hy, hclose⟩ := PhysicalNineControllability.exact_time_arbitrary_mean
    C D m hm hν ha hR hRa hsmall Φ hΦ hcontinuous hjoint
    (PhysicalTranslation.translate (-z) v₀) (PhysicalTranslation.translate (-z) v₁) h₀' h₁' T ε hT hε
  have hreach := PhysicalTranslatedControl.reaches_translate z hy
  rw [operator_realize, PhysicalTranslation.translate_neg_right,
    ← TranslatedActuatorProfiles.nine_space_eq] at hreach
  refine ⟨operator m z y, hreach, ?_⟩
  simpa only [endpoint_error_translate] using hclose

/-- Seven actual bounded measurable scalar controls in the translated
fixed profiles, preserving the mean and localized before projection. -/
theorem seven_exact_time_localized_controls {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1) (z : Plane)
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
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      ∃ w : PhysicalControlWords.Trajectory m ν
          (physicalSpan (TranslatedActuatorProfiles.seven z ha hR)) T (realize m v₀) y,
        ∃ c : ℝ → Fin 7 → ℝ,
          IsAdmissible T w.switches c ∧
            (∀ t, w.force t = ∑ i, c t i • TranslatedActuatorProfiles.seven z ha hR i) ∧
            (∀ t p, LocalTorusForcing.toTorus p ∉ ControlRegionGeometry.localizationSet z a →
              (w.force t : Plane → Plane) p = 0) ∧
            (∀ t, PhysicalMean.physicalMean (w.force t : Plane → Plane) = 0) ∧
            ‖y - realize m v₁‖ < ε := by
  obtain ⟨y, hreach, hclose⟩ := seven_exact_time_same_mean C D m hm hν
    ha hR hRa hsmall z Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ hmean T ε hT hε
  obtain ⟨w, c, hc, hrec⟩ := reaches_exists_trajectory_coefficients m
    (TranslatedActuatorProfiles.seven z ha hR) hreach
    (PhysicalPhaseSpace.realize_mem_smoothStates m v₀ h₀)
  refine ⟨y, w, c, hc, hrec, ?_, ?_, hclose⟩
  · intro t p hp
    exact TranslatedActuatorProfiles.seven_span_vanishes_outside z ha hR (by linarith)
      (w.force t) (w.force_mem t) p hp
  · intro t
    exact TranslatedActuatorProfiles.seven_span_mean_zero z ha hR (w.force t) (w.force_mem t)

/-- Nine actual bounded measurable controls with no equal-mean endpoint
restriction, localized in the same translated physical support set. -/
theorem nine_exact_time_localized_controls {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1) (z : Plane)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (v₀ v₁ : SmoothField)
    (h₀ : ∀ p, divergence (v₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (v₁ : Plane → Plane) p = 0)
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      ∃ w : PhysicalControlWords.Trajectory m ν
          (physicalSpan (TranslatedActuatorProfiles.nine z ha hR)) T (realize m v₀) y,
        ∃ c : ℝ → Fin 9 → ℝ,
          IsAdmissible T w.switches c ∧
            (∀ t, w.force t = ∑ i, c t i • TranslatedActuatorProfiles.nine z ha hR i) ∧
            (∀ t p, LocalTorusForcing.toTorus p ∉ ControlRegionGeometry.localizationSet z a →
              (w.force t : Plane → Plane) p = 0) ∧
            ‖y - realize m v₁‖ < ε := by
  obtain ⟨y, hreach, hclose⟩ := nine_exact_time_arbitrary_mean C D m hm hν
    ha hR hRa hsmall z Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ T ε hT hε
  obtain ⟨w, c, hc, hrec⟩ := reaches_exists_trajectory_coefficients m
    (TranslatedActuatorProfiles.nine z ha hR) hreach
    (PhysicalPhaseSpace.realize_mem_smoothStates m v₀ h₀)
  refine ⟨y, w, c, hc, hrec, ?_, hclose⟩
  intro t p hp
  exact TranslatedActuatorProfiles.nine_span_vanishes_outside z ha hR (by linarith)
    (w.force t) (w.force_mem t) p hp

end FlowAnalysis.TranslatedControllability
