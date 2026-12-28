module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalGlobalConnections

@[expose] public section

/-!
# All actual smooth solenoidal zero-mean directions are available

The proved rapid same-mean connection supplies the sufficient direction.
Actual solenoidality and momentum conservation supply the necessary one.
Thus the characterization below is an equivalence for every genuine
smooth physical field, not merely an invariant inclusion.

The result takes standard evolution and endpoint-continuity data as
explicit parameters. No rapid-connection or availability premise
is supplied to these theorems.
-/

noncomputable section

namespace FlowAnalysis.PhysicalGlobalIncrements

open RealSmoothSobolev TorusSobolev PhysicalStress PhysicalSevenActuators

abbrev Plane := ℝ × ℝ

/-- Every smooth solenoidal zero-mean physical direction is available for
the actual original-seven system, with no spatial support restriction. -/
theorem available_smooth_zero_mean {ν : ℝ}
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
    (h : SmoothField) (hdiv : ∀ p, divergence (h : Plane → Plane) p = 0)
    (hmean : PhysicalMean.physicalMean (h : Plane → Plane) = 0) :
    (system C m ha hR).Available (realize m h) := by
  apply (system C m ha hR).available_of_rapid_connection
    (PhysicalControlMomentum.momentum m).toLinearMap
  · intro x hx y hy hxy ε hε τ hτ
    exact PhysicalGlobalConnections.rapid_connection C D m hm hν ha hR hRa hsmall
      Φ hΦ hcontinuous hjoint x y hx hy hxy ε τ hε hτ
  · exact PhysicalPhaseSpace.realize_mem_smoothStates m h hdiv
  · exact (PhysicalControlMomentum.momentum_realize_zero_iff m h).mpr hmean

/-- Exact characterization on actual smooth physical fields. The necessary
constraints are derived from real controlled trajectories and their actual
mean conservation; the sufficient direction is the constructed global return. -/
theorem available_realize_iff {ν : ℝ}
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
    (h : SmoothField) :
    (system C m ha hR).Available (realize m h) ↔
      (∀ p, divergence (h : Plane → Plane) p = 0) ∧
        PhysicalMean.physicalMean (h : Plane → Plane) = 0 := by
  constructor
  · intro hh
    exact ⟨PhysicalPhaseSpace.available_smooth_divergence_zero m (system C m ha hR)
      (by intro x hx; exact hx) h hh,
      (PhysicalControlMomentum.momentum_realize_zero_iff m h).mp
        (PhysicalSevenActuators.available_momentum_zero C m ha hR hh)⟩
  · rintro ⟨hd, hz⟩
    exact available_smooth_zero_mean C D m hm hν ha hR hRa hsmall Φ hΦ
      hcontinuous hjoint h hd hz

end FlowAnalysis.PhysicalGlobalIncrements
