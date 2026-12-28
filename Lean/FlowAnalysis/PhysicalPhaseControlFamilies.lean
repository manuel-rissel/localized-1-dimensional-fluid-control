module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalEndpointExtension
public import FlowAnalysis.RoughTargetControlFamilies

@[expose] public section

/-!
# Fixed physical controls with standard endpoint data only on the real phase space

The free endpoint maps in these final real-order, rough-target statements
are supplied only at nonnegative times and on actual real weakly solenoidal
Sobolev fields. The extension theorem proves the ambient hypotheses used by
the preceding control construction. No complex-state or negative-time
Navier--Stokes solution is an input.

The seven or nine profiles remain fixed before the viscosity, regularity,
standard solution data, initial field, rough target, time and tolerance.
Standard solution data are explicit parameters. Initial fields in this
module are smooth.
-/

noncomputable section

namespace FlowAnalysis.PhysicalPhaseControlFamilies

open Set RealSmoothSobolev TorusSobolev PhysicalStress LocalTorusForcing
open TorusFourier TorusReal TorusWeakDivergence PhysicalActuatorCoefficients
open RealOrderPhysicalTrajectories PhysicalEndpointExtension
open scoped NNReal

abbrev Plane := ℝ × ℝ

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
          ∀ (v₀ : SmoothField) (u₁ : Sobolev r),
            (∀ p, divergence (v₀ : Plane → Plane) p = 0) →
            IsReal u₁.val → IsWeaklySolenoidal u₁.val →
            mean u₁.val = mean (realizeReal r v₀).val →
            ∀ (T ε : ℝ), 0 < T → 0 < ε →
              ∃ y : Sobolev r,
                ∃ w : Trajectory r ν (physicalSpan g) T (realizeReal r v₀) y,
                  ∃ c : ℝ → Fin 7 → ℝ,
                    IsAdmissible T w.switches c ∧
                      (∀ t, w.force t = ∑ i, c t i • g i) ∧
                      (∀ t p, toTorus p ∉ ω → (w.force t : Plane → Plane) p = 0) ∧
                      (∀ t, PhysicalMean.physicalMean (w.force t : Plane → Plane) = 0) ∧
                      ‖y - u₁‖ < ε := by
  obtain ⟨g, hg, hfd, hdim, hdiv, hmean, hcontrol⟩ :=
    RoughTargetControlFamilies.exists_seven_family hω hne
  refine ⟨g, hg, hfd, hdim, hdiv, hmean, ?_⟩
  intro ν C D r hr hν Ψ hcompatible hcontinuous hjoint
  obtain ⟨hΦ, hΦcontinuous, hΦjoint⟩ :=
    extension_conditions C.toFreeData (controlOrder r) Ψ hcompatible hcontinuous hjoint
  exact hcontrol ν C D r hr hν (extend ((controlOrder r : ℕ) : ℝ) Ψ)
    hΦ hΦcontinuous hΦjoint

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
          ∀ (v₀ : SmoothField) (u₁ : Sobolev r),
            (∀ p, divergence (v₀ : Plane → Plane) p = 0) →
            IsReal u₁.val → IsWeaklySolenoidal u₁.val →
            ∀ (T ε : ℝ), 0 < T → 0 < ε →
              ∃ y : Sobolev r,
                ∃ w : Trajectory r ν (physicalSpan g) T (realizeReal r v₀) y,
                  ∃ c : ℝ → Fin 9 → ℝ,
                    IsAdmissible T w.switches c ∧
                      (∀ t, w.force t = ∑ i, c t i • g i) ∧
                      (∀ t p, toTorus p ∉ ω → (w.force t : Plane → Plane) p = 0) ∧
                      ‖y - u₁‖ < ε := by
  obtain ⟨g, hg, hfd, hdim, hcontrol⟩ :=
    RoughTargetControlFamilies.exists_nine_family hω hne
  refine ⟨g, hg, hfd, hdim, ?_⟩
  intro ν C D r hr hν Ψ hcompatible hcontinuous hjoint
  obtain ⟨hΦ, hΦcontinuous, hΦjoint⟩ :=
    extension_conditions C.toFreeData (controlOrder r) Ψ hcompatible hcontinuous hjoint
  exact hcontrol ν C D r hr hν (extend ((controlOrder r : ℕ) : ℝ) Ψ)
    hΦ hΦcontinuous hΦjoint

end FlowAnalysis.PhysicalPhaseControlFamilies
