module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TranslatedControllability

@[expose] public section

/-!
# Fixed finite-dimensional physical controls in every nonempty open region

For a prescribed nonempty open region of the unit torus, first choose a
translated compact support ball and its geometric scale. This determines
seven or nine actual smooth periodic physical profiles. Their support,
finite dimensionality and dimension bound are proved before any viscosity,
Sobolev order, initial state, target, terminal time or error is chosen.

The literal existential quantifier for the profiles precedes all those
parameters in the final statements. Seven profiles connect arbitrary
smooth solenoidal endpoints with the same physical mean; nine remove the
mean restriction. The controls are actual bounded measurable scalar
coefficients of the fixed physical profiles, and the resulting trajectory
satisfies the genuine projected Navier--Stokes equation away from finitely
many switching times, through the established Trajectory structure.

The standard constant-force and smooth-forced evolution data and the
compatible continuous free endpoint map are explicit parameters.
-/

noncomputable section

namespace FlowAnalysis.LocalizedControlFamilies

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open LocalTorusForcing TorusFourier PhysicalActuatorCoefficients

abbrev Plane := ℝ × ℝ

/-- One seven-profile family is chosen from the open control region before
all PDE and control parameters. It provides prescribed-time approximation
on every smooth physical mean leaf, under the standard inputs. -/
theorem exists_seven_family {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 7 → SmoothField,
      (∀ i, tsupport (PhysicalMean.quotient (g i) (smooth _) (periodic _)) ⊆ ω) ∧
      FiniteDimensional ℝ (physicalSpan g) ∧
      Module.finrank ℝ (physicalSpan g) ≤ 7 ∧
      (∀ i p, divergence (g i : Plane → Plane) p = 0) ∧
      (∀ i, PhysicalMean.physicalMean (g i : Plane → Plane) = 0) ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData ν)
        (_D : SmoothForcedEvolution.Data ν) (m : ℕ), 4 ≤ m → 0 ≤ ν →
        ∀ (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ)),
          SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ →
          (∀ t : ℝ, 0 ≤ t → Continuous (Φ t)) →
          (∀ x ∈ PhysicalPhaseSpace.smoothStates m,
            ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x)) →
          ∀ (v₀ v₁ : SmoothField),
            (∀ p, divergence (v₀ : Plane → Plane) p = 0) →
            (∀ p, divergence (v₁ : Plane → Plane) p = 0) →
            PhysicalMean.physicalMean (v₁ : Plane → Plane) =
              PhysicalMean.physicalMean (v₀ : Plane → Plane) →
            ∀ (T ε : ℝ), 0 < T → 0 < ε →
              ∃ y : Sobolev (m : ℝ),
                ∃ w : PhysicalControlWords.Trajectory m ν (physicalSpan g) T (realize m v₀) y,
                  ∃ c : ℝ → Fin 7 → ℝ,
                    IsAdmissible T w.switches c ∧
                      (∀ t, w.force t = ∑ i, c t i • g i) ∧
                      (∀ t p, toTorus p ∉ ω → (w.force t : Plane → Plane) p = 0) ∧
                      (∀ t, PhysicalMean.physicalMean (w.force t : Plane → Plane) = 0) ∧
                      ‖y - realize m v₁‖ < ε := by
  obtain ⟨z, a, ha, hsmall, hlocal⟩ :=
    ControlRegionGeometry.exists_localized_scale hω hne
  have hR : 0 < a / 4 := by positivity
  let g := TranslatedActuatorProfiles.seven z ha hR
  refine ⟨g, ?_, TranslatedActuatorProfiles.seven_finiteDimensional z ha hR,
    TranslatedActuatorProfiles.seven_finrank_le z ha hR, ?_, ?_, ?_⟩
  · intro i
    exact (TranslatedActuatorProfiles.seven_quotient_tsupport z ha hR
      (by linarith) i).trans hlocal
  · exact TranslatedActuatorProfiles.seven_divergence z ha hR
  · exact TranslatedActuatorProfiles.seven_mean_zero z ha hR
  · intro ν C D m hm hν Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ hmean T ε hT hε
    obtain ⟨y, w, c, hc, hrec, houtside, hforceMean, hclose⟩ :=
      TranslatedControllability.seven_exact_time_localized_controls C D m hm hν
        ha hR rfl hsmall z Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ hmean T ε hT hε
    exact ⟨y, w, c, hc, hrec,
      fun t p hp => houtside t p (fun h => hp (hlocal h)), hforceMean, hclose⟩

/-- One nine-profile family is chosen from the open region before all PDE
and control parameters. No equality of the two endpoint means is required.
The dimension is at most nine in the actual physical force space. -/
theorem exists_nine_family {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 9 → SmoothField,
      (∀ i, tsupport (PhysicalMean.quotient (g i) (smooth _) (periodic _)) ⊆ ω) ∧
      FiniteDimensional ℝ (physicalSpan g) ∧
      Module.finrank ℝ (physicalSpan g) ≤ 9 ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData ν)
        (_D : SmoothForcedEvolution.Data ν) (m : ℕ), 4 ≤ m → 0 ≤ ν →
        ∀ (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ)),
          SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ →
          (∀ t : ℝ, 0 ≤ t → Continuous (Φ t)) →
          (∀ x ∈ PhysicalPhaseSpace.smoothStates m,
            ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x)) →
          ∀ (v₀ v₁ : SmoothField),
            (∀ p, divergence (v₀ : Plane → Plane) p = 0) →
            (∀ p, divergence (v₁ : Plane → Plane) p = 0) →
            ∀ (T ε : ℝ), 0 < T → 0 < ε →
              ∃ y : Sobolev (m : ℝ),
                ∃ w : PhysicalControlWords.Trajectory m ν (physicalSpan g) T (realize m v₀) y,
                  ∃ c : ℝ → Fin 9 → ℝ,
                    IsAdmissible T w.switches c ∧
                      (∀ t, w.force t = ∑ i, c t i • g i) ∧
                      (∀ t p, toTorus p ∉ ω → (w.force t : Plane → Plane) p = 0) ∧
                      ‖y - realize m v₁‖ < ε := by
  obtain ⟨z, a, ha, hsmall, hlocal⟩ :=
    ControlRegionGeometry.exists_localized_scale hω hne
  have hR : 0 < a / 4 := by positivity
  let g := TranslatedActuatorProfiles.nine z ha hR
  refine ⟨g, ?_, TranslatedActuatorProfiles.nine_finiteDimensional z ha hR,
    TranslatedActuatorProfiles.nine_finrank_le z ha hR, ?_⟩
  · intro i
    exact (TranslatedActuatorProfiles.nine_quotient_tsupport z ha hR
      (by linarith) i).trans hlocal
  · intro ν C D m hm hν Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ T ε hT hε
    obtain ⟨y, w, c, hc, hrec, houtside, hclose⟩ :=
      TranslatedControllability.nine_exact_time_localized_controls C D m hm hν
        ha hR rfl hsmall z Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ T ε hT hε
    exact ⟨y, w, c, hc, hrec, fun t p hp => houtside t p (fun h => hp (hlocal h)), hclose⟩

end FlowAnalysis.LocalizedControlFamilies
