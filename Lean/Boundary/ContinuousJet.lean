module
public import Boundary.ContinuousHessian
public import Boundary.InfiniteOrder
public import Boundary.SmoothGraph

/-!
# Continuous representatives for all derivatives

Every weak derivative has two further derivatives in L². Morrey's
inequality applied at each order gives continuous representatives on
the ambient plane. Indexing them by words retains the first derivative
identity from each word to the next.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open MeasureTheory Set Spatial SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev
variable {Ω Γ : Set Plane}

theorem Domain.representative_of_all_orders (h : Domain Ω Γ) {f : Vec → ℝ}
    (hf : AllOrders Ω f) :
    ∃ g : Vec → ℝ, Continuous g ∧ AllOrders Ω g ∧
      f =ᵐ[volume.restrict (region Ω)] g := by
  obtain ⟨U,hU⟩ := hf 0
  obtain ⟨g,hg,he⟩ := h2_continuous h.isOpen h.bounded (h.smooth_graph 2) U
  have eq := hU.symm.trans he
  refine ⟨g,hg,?_,eq⟩
  intro k
  obtain ⟨W,hW⟩ := hf k
  exact ⟨W,hW.trans eq⟩

theorem Domain.continuous_jet (h : Domain Ω Γ) {f : Vec → ℝ} (hf : AllOrders Ω f) :
    ∃ p : List (Fin 2) → Vec → ℝ, f =ᵐ[volume.restrict (region Ω)] p [] ∧
      (∀ l, Continuous (p l)) ∧
      ∀ l i, HasWeakDerivativeOn (region Ω) [i] (p l) (p (i :: l)) := by
  let V := {v : Vec → ℝ // Continuous v ∧ AllOrders Ω v}
  have next_exists (i : Fin 2) (v : V) :
      ∃ w : V, HasWeakDerivativeOn (region Ω) [i] v.val w.val := by
    obtain ⟨u,hu,hdu⟩ := v.property.2.derivative h.isOpen i
    obtain ⟨g,hg,ha,he⟩ := h.representative_of_all_orders hu
    exact ⟨⟨g,hg,ha⟩,hdu.congr_ae .rfl he⟩
  choose D hd using next_exists
  obtain ⟨g,hg,ha,he⟩ := h.representative_of_all_orders hf
  let P := fun l : List (Fin 2) => l.foldr D (⟨g,hg,ha⟩ : V)
  exact ⟨fun l => (P l).val,he,fun l => (P l).property.1,fun l i => hd i (P l)⟩

end LocalizedBoundary
