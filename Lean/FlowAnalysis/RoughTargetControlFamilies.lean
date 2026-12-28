module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealOrderTargetDensity
public import FlowAnalysis.LowerOrderControlFamilies

@[expose] public section

/-!
# Fixed localized controls from smooth initial fields to rough Sobolev targets

The seven or nine actual physical profiles are fixed solely by the nonempty
open control region, before the viscosity, regularity order, standard data,
initial field, target, terminal time and accuracy are chosen.

At any nonnegative real order the target is an arbitrary actual real weakly
solenoidal Sobolev class. It is first approximated by a smooth physical
target with exactly the same mean. The proved smooth-endpoint control
result is then used with half the error tolerance. The actual trajectory,
physical force and bounded measurable coefficients are retained literally.

Seven profiles preserve the actual mean; nine have no mean restriction.
The initial field in this module is smooth. `RoughInitialControlFamilies`
treats rough initial data, and `ConstructedStandardEvolution` supplies the
standard evolution properties needed by the L2 main theorem.
-/

noncomputable section

namespace FlowAnalysis.RoughTargetControlFamilies

open Set RealSmoothSobolev TorusSobolev PhysicalStress LocalTorusForcing
open TorusFourier TorusReal TorusWeakDivergence PhysicalActuatorCoefficients
open RealOrderPhysicalTrajectories

abbrev Plane := ℝ × ℝ

/-- One seven-profile family approximates every real weakly solenoidal
Sobolev target on the actual mean leaf of a smooth initial field. -/
theorem exists_seven_family {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 7 → SmoothField,
      (∀ i, tsupport (PhysicalMean.quotient (g i) (smooth _) (periodic _)) ⊆ ω) ∧
      FiniteDimensional ℝ (physicalSpan g) ∧
      Module.finrank ℝ (physicalSpan g) ≤ 7 ∧
      (∀ i p, divergence (g i : Plane → Plane) p = 0) ∧
      (∀ i, PhysicalMean.physicalMean (g i : Plane → Plane) = 0) ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData ν)
        (_D : SmoothForcedEvolution.Data ν) (r : ℝ), 0 ≤ r → 0 ≤ ν →
        ∀ (Φ : ℝ → Sobolev ((controlOrder r : ℕ) : ℝ) →
          Sobolev ((controlOrder r : ℕ) : ℝ)),
          SmoothFreeEvolution.EndpointCompatible C.toFreeData (controlOrder r) Φ →
          (∀ t : ℝ, 0 ≤ t → Continuous (Φ t)) →
          (∀ x ∈ PhysicalPhaseSpace.smoothStates (controlOrder r),
            ContinuousAt (fun p : ℝ × Sobolev ((controlOrder r : ℕ) : ℝ) =>
              Φ p.1 p.2) (0, x)) →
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
    LowerOrderControlFamilies.exists_seven_family_real hω hne
  refine ⟨g, hg, hfd, hdim, hdiv, hmean, ?_⟩
  intro ν C D r hr hν Φ hΦ hcontinuous hjoint v₀ u₁ h₀ hr₁ hd₁ hmean₁ T ε hT hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨v₁, h₁, hmean', happrox⟩ :=
    RealOrderTargetDensity.exists_smooth_same_mean_approximation
      r u₁ hr₁ hd₁ v₀ hmean₁ (ε / 2) hhalf
  obtain ⟨y, w, c, hc, hrec, houtside, hforceMean, hclose⟩ :=
    hcontrol ν C D r hr hν Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ hmean'
      T (ε / 2) hT hhalf
  refine ⟨y, w, c, hc, hrec, houtside, hforceMean, ?_⟩
  calc
    ‖y - u₁‖ ≤ ‖y - realizeReal r v₁‖ + ‖realizeReal r v₁ - u₁‖ := by
      simpa only [dist_eq_norm] using dist_triangle y (realizeReal r v₁) u₁
    _ < ε / 2 + ε / 2 := add_lt_add hclose (by simpa only [norm_sub_rev] using happrox)
    _ = ε := by ring

/-- One nine-profile family approximates arbitrary real weakly solenoidal
Sobolev targets from any smooth solenoidal initial field, without a mean
compatibility condition. -/
theorem exists_nine_family {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 9 → SmoothField,
      (∀ i, tsupport (PhysicalMean.quotient (g i) (smooth _) (periodic _)) ⊆ ω) ∧
      FiniteDimensional ℝ (physicalSpan g) ∧
      Module.finrank ℝ (physicalSpan g) ≤ 9 ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData ν)
        (_D : SmoothForcedEvolution.Data ν) (r : ℝ), 0 ≤ r → 0 ≤ ν →
        ∀ (Φ : ℝ → Sobolev ((controlOrder r : ℕ) : ℝ) →
          Sobolev ((controlOrder r : ℕ) : ℝ)),
          SmoothFreeEvolution.EndpointCompatible C.toFreeData (controlOrder r) Φ →
          (∀ t : ℝ, 0 ≤ t → Continuous (Φ t)) →
          (∀ x ∈ PhysicalPhaseSpace.smoothStates (controlOrder r),
            ContinuousAt (fun p : ℝ × Sobolev ((controlOrder r : ℕ) : ℝ) =>
              Φ p.1 p.2) (0, x)) →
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
    LowerOrderControlFamilies.exists_nine_family_real hω hne
  refine ⟨g, hg, hfd, hdim, ?_⟩
  intro ν C D r hr hν Φ hΦ hcontinuous hjoint v₀ u₁ h₀ hr₁ hd₁ T ε hT hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨v₁, h₁, _, happrox⟩ := RealOrderTargetDensity.exists_smooth_approximation
    r u₁ hr₁ hd₁ (ε / 2) hhalf
  obtain ⟨y, w, c, hc, hrec, houtside, hclose⟩ :=
    hcontrol ν C D r hr hν Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ T (ε / 2) hT hhalf
  refine ⟨y, w, c, hc, hrec, houtside, ?_⟩
  calc
    ‖y - u₁‖ ≤ ‖y - realizeReal r v₁‖ + ‖realizeReal r v₁ - u₁‖ := by
      simpa only [dist_eq_norm] using dist_triangle y (realizeReal r v₁) u₁
    _ < ε / 2 + ε / 2 := add_lt_add hclose (by simpa only [norm_sub_rev] using happrox)
    _ = ε := by ring

end FlowAnalysis.RoughTargetControlFamilies
