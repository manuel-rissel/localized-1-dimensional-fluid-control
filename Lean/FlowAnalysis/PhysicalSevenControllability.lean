module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalGlobalIncrements
public import FlowAnalysis.PhysicalAffineReference

@[expose] public section

/-!
# Prescribed-time smooth same-mean control by the fixed seven profiles

An explicit smooth affine path between arbitrary equal-mean solenoidal
physical states is a genuine forced Navier--Stokes reference. Its force
has zero mean and its projection is the realization of an actual smooth
solenoidal zero-mean field. The global available-increment theorem makes
each such value available. Actual endpoint replacement therefore gives
the prescribed time, using the fixed seven localized physical profiles.

All nonstandard control assertions in this implication are proved. The
standard constant-force and smooth time-dependent evolution data, plus
the compatible continuous free endpoint map, are still explicit inputs.
No inhabitant of those interfaces is asserted. The theorem is on the unit
torus for smooth data at integer order at least four. Translation into an
arbitrary given open control set, other period conventions, the nine-profile
mean-changing extension and rough-state solution theory remain separate.
-/

noncomputable section

namespace FlowAnalysis.PhysicalSevenControllability

open Set RealSmoothSobolev TorusSobolev PhysicalStress PhysicalSevenActuators
open PhysicalForcedReference PhysicalControlReachability

abbrev Plane := ℝ × ℝ

/-- Actual smooth equal-mean endpoints can be approximated at every
prescribed positive time by finite physical Navier--Stokes arcs driven
in the fixed seven-profile span, under the standard inputs. -/
theorem exact_time_same_mean {ν : ℝ}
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
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      Reaches m ν (physicalSpace ha hR) T (realize m v₀) y ∧
        ‖y - realize m v₁‖ < ε := by
  let ref := PhysicalAffineReference.reference ν T v₀ v₁ h₀ h₁
  have hforce : ∀ t ∈ Icc (0 : ℝ) T,
      (system C m ha hR).Available
        (projection (m : ℝ) (realize m (field ref.force t))) := by
    intro t _
    obtain ⟨w, hwdiv, hwmean, hweq⟩ :=
      PhysicalAffineReference.exists_projected_force ν T v₀ v₁ h₀ h₁ hmean t
    rw [← hweq m]
    exact PhysicalGlobalIncrements.available_smooth_zero_mean C D m hm hν
      ha hR hRa hsmall Φ hΦ hcontinuous hjoint w hwdiv hwmean
  obtain ⟨y, hreach, hclose⟩ := PhysicalEndpointReplacement.exact_time_replacement
    C.toFreeData m hm hν (physicalSpace ha hR) ref hT Φ hΦ hcontinuous
    (hjoint _ (ref.state_mem_smoothStates m ⟨hT.le, le_rfl⟩)) hforce ε hε
  have hstart : ref.state 0 = v₀ :=
    PhysicalAffineReference.reference_initial ν T v₀ v₁ h₀ h₁
  have hend : ref.state T = v₁ :=
    PhysicalAffineReference.reference_terminal ν T v₀ v₁ h₀ h₁ hT.ne'
  rw [hstart] at hreach
  rw [hend] at hclose
  exact ⟨y, hreach, hclose⟩

/-- Prescribed-time approximation with seven literal bounded measurable
scalar coefficient functions, physical force reconstruction, spatial
localization before projection, and zero actual spatial mean at all times. -/
theorem exact_time_localized_controls {ν : ℝ}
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
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      ∃ w : PhysicalControlWords.Trajectory m ν (physicalSpace ha hR) T (realize m v₀) y,
        ∃ c : ℝ → Fin 7 → ℝ,
          PhysicalActuatorCoefficients.IsAdmissible T w.switches c ∧
            (∀ t, w.force t = ∑ i, c t i • actuator ha hR i) ∧
            (∀ t p, LocalTorusForcing.toTorus p ∉ ActuatorLocalization.localizationSet a →
              (w.force t : Plane → Plane) p = 0) ∧
            (∀ t, PhysicalMean.physicalMean (w.force t : Plane → Plane) = 0) ∧
            ‖y - realize m v₁‖ < ε := by
  obtain ⟨y, hreach, hclose⟩ := exact_time_same_mean C D m hm hν ha hR hRa hsmall
    Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ hmean T ε hT hε
  obtain ⟨w, c, hc, hrec⟩ :=
    PhysicalActuatorCoefficients.reaches_exists_trajectory_coefficients m
      (actuator ha hR) hreach (PhysicalPhaseSpace.realize_mem_smoothStates m v₀ h₀)
  refine ⟨y, w, c, hc, hrec, ?_, ?_, hclose⟩
  · intro t p hp
    exact physicalSpace_vanishes_outside ha hR (by linarith)
      (w.force t) (w.force_mem t) p hp
  · intro t
    exact physicalSpace_mean_zero ha hR (w.force t) (w.force_mem t)

end FlowAnalysis.PhysicalSevenControllability
