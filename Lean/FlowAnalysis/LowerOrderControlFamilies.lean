module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LocalizedControlFamilies
public import FlowAnalysis.RealOrderPhysicalTrajectories

@[expose] public section

/-!
# Fixed localized control families at every nonnegative Sobolev order

The seven and nine physical profiles are chosen once from the prescribed
open region before the viscosity, target order, endpoints, time and accuracy.
The existing high-order control theorem is applied at max(4,m), or at
max(4,ceil(r)) for a real target order. The actual resulting trajectory is
then lowered with unchanged physical state, forcing and switches.

Every coefficient function and its admissibility certificate is retained.
The endpoint error can only decrease. Thus this passage uses no stability
or existence assertion at the lower order, and introduces no new actuator.
The standard inputs at the explicit higher order remain visible.
-/

noncomputable section

namespace FlowAnalysis.LowerOrderControlFamilies

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open LocalTorusForcing TorusFourier PhysicalActuatorCoefficients
open PhysicalSobolevLowering RealOrderPhysicalTrajectories

abbrev Plane := ℝ × ℝ

/-- The fixed seven-profile family works at every natural target order,
including orders zero and three. Standard endpoint-map inputs are used only
at the explicit higher order max(4,m). -/
theorem exists_seven_family {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 7 → SmoothField,
      (∀ i, tsupport (PhysicalMean.quotient (g i) (smooth _) (periodic _)) ⊆ ω) ∧
      FiniteDimensional ℝ (physicalSpan g) ∧
      Module.finrank ℝ (physicalSpan g) ≤ 7 ∧
      (∀ i p, divergence (g i : Plane → Plane) p = 0) ∧
      (∀ i, PhysicalMean.physicalMean (g i : Plane → Plane) = 0) ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData ν)
        (_D : SmoothForcedEvolution.Data ν) (m : ℕ), 0 ≤ ν →
        ∀ (Φ : ℝ → Sobolev ((max 4 m : ℕ) : ℝ) → Sobolev ((max 4 m : ℕ) : ℝ)),
          SmoothFreeEvolution.EndpointCompatible C.toFreeData (max 4 m) Φ →
          (∀ t : ℝ, 0 ≤ t → Continuous (Φ t)) →
          (∀ x ∈ PhysicalPhaseSpace.smoothStates (max 4 m),
            ContinuousAt (fun p : ℝ × Sobolev ((max 4 m : ℕ) : ℝ) => Φ p.1 p.2) (0, x)) →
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
  obtain ⟨g, hg, hfd, hdim, hdiv, hmean, hcontrol⟩ :=
    LocalizedControlFamilies.exists_seven_family hω hne
  refine ⟨g, hg, hfd, hdim, hdiv, hmean, ?_⟩
  intro ν C D m hν Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ hmean' T ε hT hε
  obtain ⟨y, w, c, hc, hrec, houtside, hforceMean, hclose⟩ :=
    hcontrol ν C D (max 4 m) (le_max_left _ _) hν Φ hΦ hcontinuous hjoint
      v₀ v₁ h₀ h₁ hmean' T ε hT hε
  let z := trajectory (le_max_right 4 m) w
  let wlow : PhysicalControlWords.Trajectory m ν (physicalSpan g) T
      (realize m v₀) (lowerNat m (max 4 m) (le_max_right _ _) y) :=
    { z with initial := z.initial.trans (lowerNat_realize m (max 4 m) (le_max_right _ _) v₀) }
  exact ⟨lowerNat m (max 4 m) (le_max_right _ _) y,
    wlow, c, hc, hrec, houtside, hforceMean,
    (PhysicalSobolevLowering.endpoint_error_le m (max 4 m) (le_max_right _ _) y v₁).trans_lt hclose⟩

/-- The fixed nine-profile family works at every natural target order,
including orders zero and three. Standard endpoint-map inputs are used only
at the explicit higher order max(4,m). -/
theorem exists_nine_family {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 9 → SmoothField,
      (∀ i, tsupport (PhysicalMean.quotient (g i) (smooth _) (periodic _)) ⊆ ω) ∧
      FiniteDimensional ℝ (physicalSpan g) ∧
      Module.finrank ℝ (physicalSpan g) ≤ 9 ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData ν)
        (_D : SmoothForcedEvolution.Data ν) (m : ℕ), 0 ≤ ν →
        ∀ (Φ : ℝ → Sobolev ((max 4 m : ℕ) : ℝ) → Sobolev ((max 4 m : ℕ) : ℝ)),
          SmoothFreeEvolution.EndpointCompatible C.toFreeData (max 4 m) Φ →
          (∀ t : ℝ, 0 ≤ t → Continuous (Φ t)) →
          (∀ x ∈ PhysicalPhaseSpace.smoothStates (max 4 m),
            ContinuousAt (fun p : ℝ × Sobolev ((max 4 m : ℕ) : ℝ) => Φ p.1 p.2) (0, x)) →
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
  obtain ⟨g, hg, hfd, hdim, hcontrol⟩ :=
    LocalizedControlFamilies.exists_nine_family hω hne
  refine ⟨g, hg, hfd, hdim, ?_⟩
  intro ν C D m hν Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ T ε hT hε
  obtain ⟨y, w, c, hc, hrec, houtside, hclose⟩ :=
    hcontrol ν C D (max 4 m) (le_max_left _ _) hν Φ hΦ hcontinuous hjoint
      v₀ v₁ h₀ h₁ T ε hT hε
  let z := trajectory (le_max_right 4 m) w
  let wlow : PhysicalControlWords.Trajectory m ν (physicalSpan g) T
      (realize m v₀) (lowerNat m (max 4 m) (le_max_right _ _) y) :=
    { z with initial := z.initial.trans (lowerNat_realize m (max 4 m) (le_max_right _ _) v₀) }
  exact ⟨lowerNat m (max 4 m) (le_max_right _ _) y,
    wlow, c, hc, hrec, houtside,
    (PhysicalSobolevLowering.endpoint_error_le m (max 4 m) (le_max_right _ _) y v₁).trans_lt hclose⟩

/-- The same fixed seven-profile family works at every nonnegative real
Sobolev order. The actual equation is retained in that real-order space; the
standard endpoint-map inputs remain explicit at max(4,ceil(r)). -/
theorem exists_seven_family_real {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 7 → SmoothField,
      (∀ i, tsupport (PhysicalMean.quotient (g i) (smooth _) (periodic _)) ⊆ ω) ∧
      FiniteDimensional ℝ (physicalSpan g) ∧
      Module.finrank ℝ (physicalSpan g) ≤ 7 ∧
      (∀ i p, divergence (g i : Plane → Plane) p = 0) ∧
      (∀ i, PhysicalMean.physicalMean (g i : Plane → Plane) = 0) ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData ν)
        (_D : SmoothForcedEvolution.Data ν) (r : ℝ), 0 ≤ r → 0 ≤ ν →
        ∀ (Φ : ℝ → Sobolev ((controlOrder r : ℕ) : ℝ) → Sobolev ((controlOrder r : ℕ) : ℝ)),
          SmoothFreeEvolution.EndpointCompatible C.toFreeData (controlOrder r) Φ →
          (∀ t : ℝ, 0 ≤ t → Continuous (Φ t)) →
          (∀ x ∈ PhysicalPhaseSpace.smoothStates (controlOrder r),
            ContinuousAt (fun p : ℝ × Sobolev ((controlOrder r : ℕ) : ℝ) => Φ p.1 p.2) (0, x)) →
          ∀ (v₀ v₁ : SmoothField),
            (∀ p, divergence (v₀ : Plane → Plane) p = 0) →
            (∀ p, divergence (v₁ : Plane → Plane) p = 0) →
            PhysicalMean.physicalMean (v₁ : Plane → Plane) =
              PhysicalMean.physicalMean (v₀ : Plane → Plane) →
            ∀ (T ε : ℝ), 0 < T → 0 < ε →
              ∃ y : Sobolev r,
                ∃ w : RealOrderPhysicalTrajectories.Trajectory r ν (physicalSpan g) T (realizeReal r v₀) y,
                  ∃ c : ℝ → Fin 7 → ℝ,
                    IsAdmissible T w.switches c ∧
                      (∀ t, w.force t = ∑ i, c t i • g i) ∧
                      (∀ t p, toTorus p ∉ ω → (w.force t : Plane → Plane) p = 0) ∧
                      (∀ t, PhysicalMean.physicalMean (w.force t : Plane → Plane) = 0) ∧
                      ‖y - realizeReal r v₁‖ < ε := by
  obtain ⟨g, hg, hfd, hdim, hdiv, hmean, hcontrol⟩ :=
    LocalizedControlFamilies.exists_seven_family hω hne
  refine ⟨g, hg, hfd, hdim, hdiv, hmean, ?_⟩
  intro ν C D r hr hν Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ hmean' T ε hT hε
  obtain ⟨y, w, c, hc, hrec, houtside, hforceMean, hclose⟩ :=
    hcontrol ν C D (controlOrder r) (four_le_controlOrder r) hν Φ hΦ hcontinuous hjoint
      v₀ v₁ h₀ h₁ hmean' T ε hT hε
  let z := ofNat hr (le_controlOrder r) w
  let wlow : RealOrderPhysicalTrajectories.Trajectory r ν (physicalSpan g) T
      (realizeReal r v₀) (lower r (controlOrder r : ℝ) (le_controlOrder r) y) :=
    { z with initial := z.initial.trans (lower_realize r (controlOrder r) (le_controlOrder r) v₀) }
  exact ⟨lower r (controlOrder r : ℝ) (le_controlOrder r) y,
    wlow, c, hc, hrec, houtside, hforceMean,
    (RealOrderPhysicalTrajectories.endpoint_error_le r (controlOrder r)
      (le_controlOrder r) y v₁).trans_lt hclose⟩

/-- The same fixed nine-profile family works at every nonnegative real
Sobolev order. The actual equation is retained in that real-order space; the
standard endpoint-map inputs remain explicit at max(4,ceil(r)). -/
theorem exists_nine_family_real {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 9 → SmoothField,
      (∀ i, tsupport (PhysicalMean.quotient (g i) (smooth _) (periodic _)) ⊆ ω) ∧
      FiniteDimensional ℝ (physicalSpan g) ∧
      Module.finrank ℝ (physicalSpan g) ≤ 9 ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData ν)
        (_D : SmoothForcedEvolution.Data ν) (r : ℝ), 0 ≤ r → 0 ≤ ν →
        ∀ (Φ : ℝ → Sobolev ((controlOrder r : ℕ) : ℝ) → Sobolev ((controlOrder r : ℕ) : ℝ)),
          SmoothFreeEvolution.EndpointCompatible C.toFreeData (controlOrder r) Φ →
          (∀ t : ℝ, 0 ≤ t → Continuous (Φ t)) →
          (∀ x ∈ PhysicalPhaseSpace.smoothStates (controlOrder r),
            ContinuousAt (fun p : ℝ × Sobolev ((controlOrder r : ℕ) : ℝ) => Φ p.1 p.2) (0, x)) →
          ∀ (v₀ v₁ : SmoothField),
            (∀ p, divergence (v₀ : Plane → Plane) p = 0) →
            (∀ p, divergence (v₁ : Plane → Plane) p = 0) →
            ∀ (T ε : ℝ), 0 < T → 0 < ε →
              ∃ y : Sobolev r,
                ∃ w : RealOrderPhysicalTrajectories.Trajectory r ν (physicalSpan g) T (realizeReal r v₀) y,
                  ∃ c : ℝ → Fin 9 → ℝ,
                    IsAdmissible T w.switches c ∧
                      (∀ t, w.force t = ∑ i, c t i • g i) ∧
                      (∀ t p, toTorus p ∉ ω → (w.force t : Plane → Plane) p = 0) ∧
                      ‖y - realizeReal r v₁‖ < ε := by
  obtain ⟨g, hg, hfd, hdim, hcontrol⟩ :=
    LocalizedControlFamilies.exists_nine_family hω hne
  refine ⟨g, hg, hfd, hdim, ?_⟩
  intro ν C D r hr hν Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ T ε hT hε
  obtain ⟨y, w, c, hc, hrec, houtside, hclose⟩ :=
    hcontrol ν C D (controlOrder r) (four_le_controlOrder r) hν Φ hΦ hcontinuous hjoint
      v₀ v₁ h₀ h₁ T ε hT hε
  let z := ofNat hr (le_controlOrder r) w
  let wlow : RealOrderPhysicalTrajectories.Trajectory r ν (physicalSpan g) T
      (realizeReal r v₀) (lower r (controlOrder r : ℝ) (le_controlOrder r) y) :=
    { z with initial := z.initial.trans (lower_realize r (controlOrder r) (le_controlOrder r) v₀) }
  exact ⟨lower r (controlOrder r : ℝ) (le_controlOrder r) y,
    wlow, c, hc, hrec, houtside,
    (RealOrderPhysicalTrajectories.endpoint_error_le r (controlOrder r)
      (le_controlOrder r) y v₁).trans_lt hclose⟩

end FlowAnalysis.LowerOrderControlFamilies
