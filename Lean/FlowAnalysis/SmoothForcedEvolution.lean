module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalForcedReference

@[expose] public section

/-!
# Smooth time-dependent forced Navier--Stokes evolution

The interface contains an actual physical solution for each smooth
solenoidal initial field and jointly smooth periodic physical forcing.
Only the initial condition, physical solenoidality for nonnegative times,
and the genuine Navier--Stokes derivative equation are supplied. No
stability, high bound, singular limit, availability or control conclusion
is an interface field. `ConstructedSmoothEvolution.smoothForce` constructs
an inhabitant for every positive viscosity.

The values at negative times merely allow the derivative at zero to be
written with HasDerivAt. Neither a negative-time equation nor a divergence
condition outside the nonnegative solution interval is assumed.
-/

noncomputable section

namespace FlowAnalysis.SmoothForcedEvolution

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open CanonicalLinearizedProjection PhysicalForcedReference

abbrev Plane := ℝ × ℝ

structure Data (ν : ℝ) where
  curve : SmoothField → Family → ℝ → SmoothField
  initial : ∀ v F, curve v F 0 = v
  divergence : ∀ v : SmoothField,
    (∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) →
    ∀ F t, 0 ≤ t → ∀ p, PhysicalStress.divergence (curve v F t : Plane → Plane) p = 0
  hasDerivAt : ∀ v : SmoothField,
    (∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) →
    ∀ F m t, 0 ≤ t → HasDerivAt (fun s => realize m (curve v F s))
      (PhysicalControlReachability.rhs m ν (curve v F t) (field F t)) t

namespace Data

variable {ν : ℝ} (D : Data ν)

/-- Restriction of the actual physical equation gives the reference input
required by the already proved endpoint replacement theorem. -/
def reference (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0)
    (F : Family) (T : ℝ) : Reference ν T where
  state := D.curve v F
  force := F
  divergence := fun t ht => D.divergence v hv F t ht.1
  hasDerivAt := fun m t ht => D.hasDerivAt v hv F m t ht.1

@[simp] theorem reference_force (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0)
    (F : Family) (T : ℝ) : (D.reference v hv F T).force = F := rfl

@[simp] theorem reference_state (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0)
    (F : Family) (T t : ℝ) : (D.reference v hv F T).state t = D.curve v F t := rfl

@[simp] theorem reference_initial (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0)
    (F : Family) (T : ℝ) : (D.reference v hv F T).state 0 = v := D.initial v F

@[simp] theorem realize_reference_initial (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0)
    (F : Family) (T : ℝ) (m : ℕ) :
    realize m ((D.reference v hv F T).state 0) = realize m v := by
  rw [reference_initial]

end Data

end FlowAnalysis.SmoothForcedEvolution
