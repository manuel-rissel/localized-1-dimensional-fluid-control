module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalSplittingConvergence
public import FlowAnalysis.PhysicalActuatorCoefficients

@[expose] public section

/-!
# Exact-time replacement by actual physical controls

The physical local defect, exact-energy stability, and finite-mesh bootstrap
supply convergent ideal splittings. The finite-word implementation and
padding theorem turn these into an actual controlled
endpoint at exactly the prescribed terminal time.

The reachability relation in the conclusions consists of finite actual
Navier--Stokes arcs. Its literal trajectory and finite-profile coefficient
consequences are included. No splitting estimate, evolving high bound,
splitting convergence, or abstract reachability law is an input here.

Standard free-solution data and continuity of their compatible ambient
endpoint map are explicit parameters. Availability of the projected
reference forcing is the control-theoretic hypothesis; the separate
seven-actuator specialization derives it for the initial quadratic extension.
-/

noncomputable section

namespace FlowAnalysis.PhysicalEndpointReplacement

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open PhysicalControlReachability PhysicalForcedReference PhysicalControlWords

/-- A compatible free endpoint is reached in every nonnegative duration,
including zero. The zero-time identity follows from the actual free data. -/
theorem free_reaches_nonnegative {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (E : Submodule ℝ SmoothField)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (t : ℝ) (ht : 0 ≤ t) (x : Sobolev (m : ℝ))
    (hx : x ∈ (reachability D m E).smooth) :
    (reachability D m E).reaches t x (Φ t x) := by
  rcases lt_or_eq_of_le ht with ht | ht
  · exact free_reaches D m E Φ hΦ t ht x hx
  · subst t
    obtain ⟨u, hu, rfl⟩ := hx
    rw [SmoothFreeEvolution.endpoint_initial D m Φ hΦ u hu]
    exact Reaches.refl _

/-- Replacement of an actual smooth forced reference at exactly its
terminal time, using the actual physical actuator reachability relation. -/
theorem exact_time_replacement {ν T : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν) (E : Submodule ℝ SmoothField)
    (v : Reference ν T) (hT : 0 < T)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2)
      (0, realize m (v.state T)))
    (hforce : ∀ t ∈ Icc (0 : ℝ) T,
      (reachability D m E).Available
        (projection (m : ℝ) (realize m (field v.force t))))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      Reaches m ν E T (realize m (v.state 0)) y ∧
        ‖y - realize m (v.state T)‖ < ε := by
  apply EndpointReplacement.exact_time_replacement_of_splittings
    (reachability D m E) (fun p => Φ p.1 p.2)
    (free_reaches_nonnegative D m E Φ hΦ) hcontinuous
    (fun t => realize m (v.state t)) (realize m (v.state 0))
    (v.state_mem_smoothStates m ⟨le_rfl, hT.le⟩) T hT hjoint
    (SmoothFreeEvolution.endpoint_initial D m Φ hΦ (v.state T)
      (v.divergence T ⟨hT.le, le_rfl⟩))
    (v.state_continuousAt m ⟨hT.le, le_rfl⟩) ?_ ε hε
  intro L hL hLT η hη
  exact PhysicalSplittingConvergence.exists_splitting D m hm hν
    (reachability D m E) v Φ hΦ hforce L hL hLT.le η hη

/-- The replacement has a literal physical state and bounded measurable
physical force on one interval, with finitely many switching times. -/
theorem exact_time_trajectory {ν T : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν) (E : Submodule ℝ SmoothField)
    (v : Reference ν T) (hT : 0 < T)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2)
      (0, realize m (v.state T)))
    (hforce : ∀ t ∈ Icc (0 : ℝ) T,
      (reachability D m E).Available
        (projection (m : ℝ) (realize m (field v.force t))))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      Nonempty (Trajectory m ν E T (realize m (v.state 0)) y) ∧
        ‖y - realize m (v.state T)‖ < ε := by
  obtain ⟨y, hy, hclose⟩ := exact_time_replacement D m hm hν E v hT
    Φ hΦ hcontinuous hjoint hforce ε hε
  exact ⟨y, PhysicalControlWords.exists_trajectory hy
    (v.state_mem_smoothStates m ⟨le_rfl, hT.le⟩), hclose⟩

/-- For a fixed finite family of actual spatial profiles, replacement
supplies bounded measurable scalar coefficients in those same profiles.
The reconstruction is equality of physical fields before Leray projection. -/
theorem exact_time_control_coefficients {ν T : ℝ} {N : ℕ}
    (D : SmoothFreeEvolution.Data ν) (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    (g : Fin N → SmoothField) (v : Reference ν T) (hT : 0 < T)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2)
      (0, realize m (v.state T)))
    (hforce : ∀ t ∈ Icc (0 : ℝ) T,
      (reachability D m (PhysicalActuatorCoefficients.physicalSpan g)).Available
        (projection (m : ℝ) (realize m (field v.force t))))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      ∃ w : Trajectory m ν (PhysicalActuatorCoefficients.physicalSpan g)
          T (realize m (v.state 0)) y,
        ∃ c : ℝ → Fin N → ℝ,
          PhysicalActuatorCoefficients.IsAdmissible T w.switches c ∧
            (∀ t, w.force t = ∑ i, c t i • g i) ∧
            ‖y - realize m (v.state T)‖ < ε := by
  obtain ⟨y, hy, hclose⟩ := exact_time_replacement D m hm hν
    (PhysicalActuatorCoefficients.physicalSpan g) v hT
    Φ hΦ hcontinuous hjoint hforce ε hε
  obtain ⟨w, c, hc, hrec⟩ :=
    PhysicalActuatorCoefficients.reaches_exists_trajectory_coefficients m g hy
      (v.state_mem_smoothStates m ⟨le_rfl, hT.le⟩)
  exact ⟨y, w, c, hc, hrec, hclose⟩

end FlowAnalysis.PhysicalEndpointReplacement
