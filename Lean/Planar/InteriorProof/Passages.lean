module

public import Planar.InteriorProof.Dynamics
public import Planar.InteriorProof.CompactReturn
public import Planar.InteriorProof.Seed

/-!
# From the two kinds of Euler passage to the original return inputs

The residual test uses a common space for all start data and compact
families. Every finite schedule is realized by scalar pulses. Closedness
and the smoothing step then apply to the original endpoint families.
-/

@[expose] public noncomputable section
namespace Planar.Interior
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {w : X Ω} {z : Plane} {a : ℝ}

namespace Seed

/-- Residual and regularity obligations for a single endpoint evolution.
The endpoint and source conditions are precisely the three memberships
appearing in the return rule. -/
def matched (dom : Domain Ω Γ) (w : X Ω) : Returns.Rule (X Ω) :=
  fun x y f U => x ∈ space dom w → y ∈ space dom w → f ∈ space dom w →
    ∀ v ∈ core dom w, SmallResidual w (U v) ∧
      curl Ω (U v) ∈ TestSpace Ω ∧ circulation (U v) = circulation v

theorem matched_stable (dom : Domain Ω Γ) (w : X Ω) :
    Returns.Stable (matched dom w) (space dom w) :=
  stable_of_residual dom _ fun _ _ _ _ hr => hr

end Seed

/-- The two remaining estimates for the constructed constant backgrounds. -/
def ConstantPassages (dom : Domain Ω Γ) (w : X Ω) : Prop :=
  ∀ D : Set Plane, ∀ u : tests dom D, ∀ t : ℝ,
    u.val ∈ Seed.space dom w → Tests.B u u ∈ Seed.space dom w →
    ∀ v ∈ Seed.core dom w, Seed.SmallResidual w (Transport.linearized u t v) ∧
      Transport.SmoothInside (curl Ω (Transport.linearized u t v))

theorem ConstantPassages.paths (hc : ConstantPassages dom w) (D : Set Plane) :
    Tests.PhysicalPaths dom D (Seed.matched dom w) := by
  apply Transport.paths
  rintro _ _ _ _ ⟨D,u,t,rfl,rfl,rfl,rfl⟩
  intro hu _ hb v hv
  obtain ⟨hres,hs⟩ := hc D u t hu hb v hv
  exact ⟨hres,Transport.linearized_test u t hv.2.1 hs,Transport.linearized_circulation u t v⟩

/-- With the two Euler passage constructions, all three clauses of
the original return inputs hold for the explicit velocity. -/
theorem return_inputs_of_passages (dom : Domain Ω Γ) (c : Chart Ω Γ)
    (ha : 0 < a) (hΩ : Shifts.disk z (3*a) ⊆ Ω)
    (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z)
    (hc : ConstantPassages dom w)
    (hr : Shifts.RotationsData dom a z (Seed.matched dom w)) : ReturnInputs c w := by
  obtain ⟨hpol,htr⟩ := Shifts.physical_classification ha hΩ hw hr
    (fun D _ _ => hc.paths D)
  exact Seed.return_inputs dom c (ω := Ω) Subset.rfl ha (fun _ hx => hΩ hx) hw
    (Seed.matched dom w) hpol htr (Seed.matched_stable dom w)

end Planar.Interior
