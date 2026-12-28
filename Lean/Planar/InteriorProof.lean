module

public import Planar.InteriorProof.Passages
public import Planar.InteriorProof.Values

/-!
# Bounded-domain interior control

The local saturation, admissible field, propagation and terminal
arguments for the explicit three-vortex profile are linked here.
The two passage constructions in §4 remain hypotheses. This file
contains no declaration asserting the unconditional control theorem.
-/

@[expose] public noncomputable section
namespace Planar.Interior
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial

/-- The remaining tasks concern only constant paths and the two
rotating backgrounds. Neither the observation nor the terminal time
enters the construction of the spatial profile. -/
def EulerPassages : Prop :=
  ∀ {Ω Γ : Set Plane} (dom : Domain Ω Γ) (z : Plane) (a : ℝ), 0 < a →
    Shifts.disk z (3*a) ⊆ Ω → ∀ w : X Ω,
    (⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) →
    ConstantPassages dom w ∧ Shifts.RotationsData dom a z (Seed.matched dom w)

/-- Conditional conclusion with the original statement as its codomain. -/
theorem interior_of_euler_passages (h : EulerPassages) : InteriorStatement := by
  apply interior_of_return_inputs
  intro Ω Γ ω dom hsub _ _ z a ha hω c w hw
  have hΩ : Shifts.disk z (3*a) ⊆ Ω := fun x hx => hsub (hω x hx)
  obtain ⟨hc,hr⟩ := h dom z a ha hΩ w hw
  exact return_inputs_of_passages dom c ha hΩ hw hc hr

end Planar.Interior
