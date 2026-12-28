module
public import Boundary.ContinuousJet
public import Boundary.ContinuousPartial
public import Boundary.LocalRegularity

/-!
# The local extension problem at the wall

The family p is indexed by words of coordinate derivatives. Its members
are continuous on the ambient plane. Only their values on the closure
are prescribed, and the derivative identities hold in the open set.
The extension question is local and independent of the Poisson equation.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Filter Spatial MeasureTheory
open scoped Topology ContDiff

variable {Ω Γ : Set Plane}

def ClassicalFamily (Ω : Set Plane) (p : List (Fin 2) → Vec → ℝ) : Prop :=
  (∀ l, Continuous (p l)) ∧
    ∀ l i, ∀ x ∈ region Ω,
      HasDerivAt (fun t : ℝ => p l (x + t • unit i)) (p (i :: l) x) 0

def LocalSmoothExtension (Ω : Set Plane) : Prop :=
  ∀ p : List (Fin 2) → Vec → ℝ, ClassicalFamily Ω p →
    ∀ z ∈ frontier Ω, ∃ g : Plane → ℝ, ∀ᶠ y in 𝓝 z,
      ContDiffAt ℝ ∞ g y ∧ (y ∈ Ω → g y = p [] (vectorEquiv y))

theorem Domain.classical_family (h : Domain Ω Γ) {f : Vec → ℝ} (hf : AllOrders Ω f) :
    ∃ p : List (Fin 2) → Vec → ℝ, f =ᵐ[volume.restrict (region Ω)] p [] ∧
      ClassicalFamily Ω p := by
  obtain ⟨p,he,hp,hd⟩ := h.continuous_jet hf
  exact ⟨p,he,hp,fun l i => continuous_partial (region_open h.isOpen)
    (hp l) (hp (i :: l)) (hd l i)⟩

end LocalizedBoundary
