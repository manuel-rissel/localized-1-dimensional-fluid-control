module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalFreePulse
public import FlowAnalysis.PhysicalControlReachability

@[expose] public section

/-!
# Quadratic extension for actual physical finite-control reachability

The shifted-free limit and free-reachability hypotheses of the quadratic
extension theorem follow from the physical free curves and solution arcs.
The standard free-evolution data, endpoint identification, and fixed-time
endpoint continuity are explicit parameters. Available directions refer to the physical
arc relation; no arbitrary reachability relation is used here.
-/

noncomputable section

namespace FlowAnalysis.PhysicalQuadraticControl

open RealSmoothSobolev TorusSobolev CoreTransportSobolev PhysicalQuadratic
open PhysicalControlReachability

variable {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (E : Submodule ℝ SmoothField)

/-- The universal shifted limit holds for the actual physical available
smooth shifts; their solenoidality follows from actual reachable endpoints. -/
theorem shifted_limit (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ) (hν : 0 ≤ ν) :
    PhysicalAvailability.HasPhysicalShiftedLimit m (reachability D m E) Φ :=
  PhysicalFreePulse.hasPhysicalShiftedLimit D m (reachability D m E) le_rfl Φ hΦ hν

/-- Actual stationary available physical directions generate both signs of
their actual mixed interaction. No pulse-limit or free-reachability premise
remains; these are theorems about the supplied standard physical evolution. -/
theorem available_mixed (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 < t → Continuous (Φ t)) (hν : 0 ≤ ν)
    (u v : SmoothField)
    (hu : (reachability D m E).Available (realize m u))
    (hv : (reachability D m E).Available (realize m v))
    (hstationary_u : selfConvection m u (smooth u) (periodic u) = 0)
    (hstationary_v : selfConvection m v (smooth v) (periodic v) = 0) :
    (reachability D m E).Available
      (projectedMixed m u v (smooth u) (smooth v) (periodic u) (periodic v)) :=
  PhysicalAvailability.available_physical_mixed m (reachability D m E) Φ
    (free_reaches D m E Φ hΦ) hcontinuous (shifted_limit D m E Φ hΦ hν)
    u v (smooth u) (smooth v) (periodic u) (periodic v) hu hv hstationary_u hstationary_v

end FlowAnalysis.PhysicalQuadraticControl
