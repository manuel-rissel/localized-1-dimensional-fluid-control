module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RoughPhysicalTrajectories
public import FlowAnalysis.PhysicalPhaseControlFamilies

@[expose] public section

/-!
# Fixed localized physical controls from rough initial states

A positive half interval follows the supplied actual regularizing free
curve. Its state at that time is smooth and solenoidal. The existing
fixed-family result then reaches the requested rough Sobolev target to the
chosen accuracy in the remaining half interval. The proved prepend operation
retains the exact L2 initial trace, actual physical PDE and original profiles.

Seven controls require equality of the actual initial and target means. The
needed mean identity at the handoff follows from the proved free momentum
conservation. Nine controls impose no mean restriction. The literal original
coefficients are zero before the handoff and shifted afterwards.

The standard evolution interfaces, including the regularizing free curve,
are explicit parameters. The result claims no additional
weak/mild/energy-class identification and no higher-order continuity at a
rough initial state. Standard endpoint maps are required only on the actual
real solenoidal phase space and only at nonnegative times.
-/

noncomputable section

namespace FlowAnalysis.RoughInitialControlFamilies

open Set RealSmoothSobolev TorusSobolev PhysicalStress LocalTorusForcing
open TorusFourier TorusReal TorusWeakDivergence PhysicalActuatorCoefficients
open RealOrderPhysicalTrajectories PhysicalEndpointExtension RoughPhysicalTrajectories
open scoped NNReal

abbrev Plane := ℝ × ℝ

/-- One fixed seven-profile family controls from an actual L2 initial trace
to every real weakly solenoidal Hr target, conditional on the displayed
standard regularizing free curve and physical-phase endpoint data. -/
theorem exists_seven_family {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 7 → SmoothField,
      (∀ i, tsupport (PhysicalMean.quotient (g i) (smooth _) (periodic _)) ⊆ ω) ∧
      FiniteDimensional ℝ (physicalSpan g) ∧
      Module.finrank ℝ (physicalSpan g) ≤ 7 ∧
      (∀ i p, divergence (g i : Plane → Plane) p = 0) ∧
      (∀ i, PhysicalMean.physicalMean (g i : Plane → Plane) = 0) ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData ν)
        (_D : SmoothForcedEvolution.Data ν) (r : ℝ), 0 ≤ r → 0 ≤ ν →
        ∀ (Ψ : ℝ≥0 → Phase ((controlOrder r : ℕ) : ℝ) →
          Phase ((controlOrder r : ℕ) : ℝ)),
          Compatible C.toFreeData (controlOrder r) Ψ →
          (∀ t, Continuous (Ψ t)) →
          (∀ (v : SmoothField)
            (hv : ∀ p, divergence (v : Plane → Plane) p = 0),
            ContinuousAt
              (fun p : ℝ≥0 × Phase ((controlOrder r : ℕ) : ℝ) => Ψ p.1 p.2)
              (0, ofSmooth (controlOrder r) v hv)) →
          ∀ (x : Sobolev ((0 : ℕ) : ℝ)) (_free : RegularizingFreeCurve ν x) (u₁ : Sobolev r),
            IsReal u₁.val → IsWeaklySolenoidal u₁.val →
            mean u₁.val = mean x.val →
            ∀ (T ε : ℝ), 0 < T → 0 < ε →
              ∃ y : Sobolev r,
                ∃ w : RoughPhysicalTrajectories.Trajectory r ν (physicalSpan g) T x y,
                  ∃ c : ℝ → Fin 7 → ℝ,
                    IsAdmissible T w.switches c ∧
                      (∀ t, w.force t = ∑ i, c t i • g i) ∧
                      (∀ t p, toTorus p ∉ ω → (w.force t : Plane → Plane) p = 0) ∧
                      (∀ t, PhysicalMean.physicalMean (w.force t : Plane → Plane) = 0) ∧
                      ‖y - u₁‖ < ε := by
  obtain ⟨g, hg, hfd, hdim, hdiv, hmean, hcontrol⟩ :=
    PhysicalPhaseControlFamilies.exists_seven_family hω hne
  refine ⟨g, hg, hfd, hdim, hdiv, hmean, ?_⟩
  intro ν C D r hr hν Ψ hcompatible hcontinuous hjoint x free u₁ hr₁ hd₁ hmean₁ T ε hT hε
  have hhalf : 0 < T / 2 := by positivity
  have hmeanStart : mean u₁.val = mean (realizeReal r (free.smoothState (T / 2))).val :=
    hmean₁.trans (free.mean_smoothState r hhalf).symm
  obtain ⟨y, w, c, hc, hrec, houtside, hforceMean, hclose⟩ :=
    hcontrol ν C D r hr hν Ψ hcompatible hcontinuous hjoint
      (free.smoothState (T / 2)) u₁ (free.divergence (T / 2) hhalf)
      hr₁ hd₁ hmeanStart (T / 2) ε hhalf hε
  let P : ℝ → Prop := fun S => ∃ y : Sobolev r,
      ∃ W : RoughPhysicalTrajectories.Trajectory r ν (physicalSpan g)
          S x y,
        ∃ d : ℝ → Fin 7 → ℝ,
          IsAdmissible S W.switches d ∧
            (∀ t, W.force t = ∑ i, d t i • g i) ∧
            (∀ t p, toTorus p ∉ ω → (W.force t : Plane → Plane) p = 0) ∧
            (∀ t, PhysicalMean.physicalMean (W.force t : Plane → Plane) = 0) ∧
            ‖y - u₁‖ < ε
  have result : P (T / 2 + T / 2) := by
    obtain ⟨hadm, hrec'⟩ := prepend_coefficients g free hhalf w c hc hrec
    refine ⟨y, prepend free hhalf w, DelayedControlCoefficients.delay (T / 2) c,
      hadm, hrec', ?_, ?_, hclose⟩
    · exact prepend_force_property free hhalf w
        (fun f => ∀ p, toTorus p ∉ ω → (f : Plane → Plane) p = 0)
        (fun _ _ => rfl) houtside
    · exact prepend_force_property free hhalf w
        (fun f => PhysicalMean.physicalMean (f : Plane → Plane) = 0)
        (by simp [PhysicalMean.physicalMean]) hforceMean
  exact Eq.mp (congrArg P (show T / 2 + T / 2 = T by ring)) result

/-- One fixed nine-profile family controls from an actual L2 initial trace
to every real weakly solenoidal Hr target, conditional on the displayed
standard regularizing free curve and physical-phase endpoint data. -/
theorem exists_nine_family {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 9 → SmoothField,
      (∀ i, tsupport (PhysicalMean.quotient (g i) (smooth _) (periodic _)) ⊆ ω) ∧
      FiniteDimensional ℝ (physicalSpan g) ∧
      Module.finrank ℝ (physicalSpan g) ≤ 9 ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData ν)
        (_D : SmoothForcedEvolution.Data ν) (r : ℝ), 0 ≤ r → 0 ≤ ν →
        ∀ (Ψ : ℝ≥0 → Phase ((controlOrder r : ℕ) : ℝ) →
          Phase ((controlOrder r : ℕ) : ℝ)),
          Compatible C.toFreeData (controlOrder r) Ψ →
          (∀ t, Continuous (Ψ t)) →
          (∀ (v : SmoothField)
            (hv : ∀ p, divergence (v : Plane → Plane) p = 0),
            ContinuousAt
              (fun p : ℝ≥0 × Phase ((controlOrder r : ℕ) : ℝ) => Ψ p.1 p.2)
              (0, ofSmooth (controlOrder r) v hv)) →
          ∀ (x : Sobolev ((0 : ℕ) : ℝ)) (_free : RegularizingFreeCurve ν x) (u₁ : Sobolev r),
            IsReal u₁.val → IsWeaklySolenoidal u₁.val →
            ∀ (T ε : ℝ), 0 < T → 0 < ε →
              ∃ y : Sobolev r,
                ∃ w : RoughPhysicalTrajectories.Trajectory r ν (physicalSpan g) T x y,
                  ∃ c : ℝ → Fin 9 → ℝ,
                    IsAdmissible T w.switches c ∧
                      (∀ t, w.force t = ∑ i, c t i • g i) ∧
                      (∀ t p, toTorus p ∉ ω → (w.force t : Plane → Plane) p = 0) ∧
                      ‖y - u₁‖ < ε := by
  obtain ⟨g, hg, hfd, hdim, hcontrol⟩ :=
    PhysicalPhaseControlFamilies.exists_nine_family hω hne
  refine ⟨g, hg, hfd, hdim, ?_⟩
  intro ν C D r hr hν Ψ hcompatible hcontinuous hjoint x free u₁ hr₁ hd₁ T ε hT hε
  have hhalf : 0 < T / 2 := by positivity
  obtain ⟨y, w, c, hc, hrec, houtside, hclose⟩ :=
    hcontrol ν C D r hr hν Ψ hcompatible hcontinuous hjoint
      (free.smoothState (T / 2)) u₁ (free.divergence (T / 2) hhalf)
      hr₁ hd₁ (T / 2) ε hhalf hε
  let P : ℝ → Prop := fun S => ∃ y : Sobolev r,
      ∃ W : RoughPhysicalTrajectories.Trajectory r ν (physicalSpan g)
          S x y,
        ∃ d : ℝ → Fin 9 → ℝ,
          IsAdmissible S W.switches d ∧
            (∀ t, W.force t = ∑ i, d t i • g i) ∧
            (∀ t p, toTorus p ∉ ω → (W.force t : Plane → Plane) p = 0) ∧
            ‖y - u₁‖ < ε
  have result : P (T / 2 + T / 2) := by
    obtain ⟨hadm, hrec'⟩ := prepend_coefficients g free hhalf w c hc hrec
    refine ⟨y, prepend free hhalf w, DelayedControlCoefficients.delay (T / 2) c,
      hadm, hrec', ?_, hclose⟩
    exact prepend_force_property free hhalf w
      (fun f => ∀ p, toTorus p ∉ ω → (f : Plane → Plane) p = 0)
      (fun _ _ => rfl) houtside
  exact Eq.mp (congrArg P (show T / 2 + T / 2 = T by ring)) result

end FlowAnalysis.RoughInitialControlFamilies
