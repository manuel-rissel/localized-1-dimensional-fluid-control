module

public import Boundary.Change
public import PDE.Spaces.Sobolev.Calculus.Slicing.HigherOrder
public import PDE.Spaces.Sobolev.Foundations.WeakDerivatives.Uniqueness

/-!
# Differentiating a function with Sobolev regularity of every order

The representatives at different orders can be chosen independently.
Extract the desired partial derivative in each Sobolev space. Uniqueness
in distributions then identifies all the resulting base representatives
almost everywhere with a single function.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Spatial
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev

def AllOrders (Ω : Set Plane) (f : Vec → ℝ) : Prop :=
  ∀ k : ℕ, ∃ W : W^{k+2,2}(region Ω),
    baseRepresentative W =ᵐ[volume.restrict (region Ω)] f

theorem AllOrders.derivatives {Ω : Set Plane} (ho : IsOpen Ω) {f : Vec → ℝ}
    (h : AllOrders Ω f) (α : List (Fin 2)) :
    ∃ g : Vec → ℝ, AllOrders Ω g ∧ HasWeakDerivativeOn (region Ω) α f g := by
  have hj (k : ℕ) : ∃ W : W^{k+2,2}(region Ω),
      HasWeakDerivativeOn (region Ω) α f (baseRepresentative W) := by
    obtain ⟨U,hU⟩ := h (α.length + k)
    refine ⟨derivativeWordCLM (r := k+2) α (by omega) U,?_⟩
    rw [baseRepresentative_derivativeWordCLM]
    exact (U.property.hasWeakDerivativeOn_list α (by omega)).congr_ae hU .rfl
  obtain ⟨W,hW⟩ := hj 0
  refine ⟨baseRepresentative W,?_,hW⟩
  intro k
  obtain ⟨V,hV⟩ := hj k
  exact ⟨V,hV.unique_ae (region_open ho) hW⟩

theorem AllOrders.derivative {Ω : Set Plane} (ho : IsOpen Ω) {f : Vec → ℝ}
    (h : AllOrders Ω f) (i : Fin 2) :
    ∃ g : Vec → ℝ, AllOrders Ω g ∧ HasWeakDerivativeOn (region Ω) [i] f g :=
  h.derivatives ho [i]

end LocalizedBoundary.Spatial
