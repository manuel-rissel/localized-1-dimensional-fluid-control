module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Limit
public import Planar.Multiple.ShortPulses

/-! # Proposition 4.3 for the closure of available directions with smooth curl -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

variable {w ξ : ℝ → Plane → ℝ} {U : ℝ → Plane → Plane}
  {n : ℕ} {a b C : ℝ}

open SmoothFlow
variable {Z : VectorField (ℝ × Plane)} {Y : Motion Ω} {W : Data Ω}

open WallEvolution

variable {ι : Type} [Fintype ι] {F : ι → X Ω}

theorem maps_tests {x y f : X Ω} {U : X Ω →L[ℝ] X Ω}
    (h : rule dom x y f U) {v : X Ω} (hv : curl Ω v ∈ TestSpace Ω) :
    curl Ω (U v) ∈ TestSpace Ω := by
  obtain ⟨_,_,_,_,hd,_,hs,_,_,_,rfl⟩ := h
  exact preserves_tests hd hs hv

/-- Only the endpoints and the constant source must be in the closure of the available increments.
The transported direction itself may be chosen from the smooth core. -/
theorem maps_core {x y f : X Ω} {U : X Ω →L[ℝ] X Ω}
    (h : rule dom x y f U) (hx : x ∈ Multiple.space dom F)
    (hy : y ∈ Multiple.space dom F) (hf : f ∈ Multiple.space dom F)
    {v : X Ω} (hv : v ∈ Multiple.core dom F) : U v ∈ Multiple.core dom F := by
  have hi := Multiple.space_le dom F
  have hav := WallEvolution.stable dom F _ _ _ _ h (hi hx) (hi hy) (hi hf) v hv.1
  obtain ⟨_,ht,hm⟩ := (Multiple.mem_core dom).mp hv
  exact (Multiple.mem_core dom).mpr ⟨Multiple.available_of_universal dom hav,
    maps_tests h ht,(AngularExample.mass_conserved h _).trans hm⟩

/-- The Euler return property for the precise closed space of available increments, with
no saturation hypothesis on the finite family. -/
theorem stable (dom : Domain Ω Γ) (F : ι → X Ω) :
    Returns.Stable (rule dom) (Multiple.space dom F) := by
  intro x y f U h hx hy hf v hv
  exact closure_minimal (s := (Multiple.core dom F : Set (X Ω)))
    (t := U ⁻¹' (Multiple.space dom F : Set (X Ω)))
    (fun _ ha => (Multiple.core dom F).le_topologicalClosure (maps_core h hx hy hf ha))
    ((Multiple.core dom F).isClosed_topologicalClosure.preimage U.continuous) hv

/-- Proposition 4.3 on a bounded domain. -/
theorem reversal_return_rule (hd : Driven dom Y W S) (hs : s ∈ Icc 0 S)
    (hx : state dom (Y.q 0) ∈ Multiple.space dom F)
    (hy : state dom (Y.q S) ∈ Multiple.space dom F)
    (hf : state dom W ∈ Multiple.space dom F) :
    MapsTo (evolution hd.rich hs) (Multiple.space dom F) (Multiple.space dom F) := by
  rcases (hs.1.trans hs.2).eq_or_lt with hS|hS
  · have he : s = S := le_antisymm hs.2 (hS.symm.le.trans hs.1)
    subst s
    intro v hv
    rw [WallEvolution.terminal hd.rich hS.le]
    exact hv
  · exact fun v hv => stable dom F _ _ _ _ ⟨S,hS,Y,W,hd,s,hs,rfl,rfl,rfl,rfl⟩ hx hy hf v hv

/-- The inclusion used just after Proposition 4.3, by the minimality of S(H). -/
theorem generated_le (dom : Domain Ω Γ) (hw : ∀ i, curl Ω (F i) ∈ TestSpace Ω)
    (hm : ∀ i, circulation (F i) = 0) :
    WallEvolution.generated dom (range F) ≤ Multiple.space dom F :=
  Returns.minimal (Multiple.core dom F).isClosed_topologicalClosure
    (fun _ h => Multiple.span_le dom hw hm (Submodule.subset_span h)) (stable dom F)

end Planar.Interior.SmoothReturn
