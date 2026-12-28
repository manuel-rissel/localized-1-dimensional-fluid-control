module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FiniteSpanning
public import FlowAnalysis.GreenLogarithm

@[expose] public section

/-!
# Planar spanning from nonzero directional detection

For every nonzero direction, a family contains a vector with nonzero
Euclidean-coordinate pairing.  Choosing one detected vector and then
testing its perpendicular produces a genuinely nonzero determinant.
This elementary argument converts the Green-kernel test detection into
the exact spanning hypothesis needed by the finite compactness theorem.
-/

namespace FlowAnalysis.PlanarDualSpanning

open Set FlowAccessibility FiniteSpanning

abbrev Plane := ℝ × ℝ

theorem exists_pair_of_directional_detection {I : Type*} (Z : I → Plane)
    (h : ∀ e : Plane, e ≠ 0 → ∃ i, GreenLogarithm.dot e (Z i) ≠ 0) :
    ∃ i j, planeDet (Z i) (Z j) ≠ 0 := by
  obtain ⟨i, hi⟩ := h (1, 0) (by simp)
  have hu : Z i ≠ 0 := by
    intro hz
    exact hi (by simp [hz, GreenLogarithm.dot])
  have he : (-(Z i).2, (Z i).1) ≠ (0 : Plane) := by
    intro hz
    apply hu
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    apply Prod.ext
    · exact h₂
    · simpa using h₁
  obtain ⟨j, hj⟩ := h (-(Z i).2, (Z i).1) he
  refine ⟨i, j, ?_⟩
  intro hdet
  apply hj
  dsimp [planeDet, GreenLogarithm.dot] at *
  linarith

theorem span_eq_top_of_directional_detection {I : Type*} (Z : I → Plane)
    (h : ∀ e : Plane, e ≠ 0 → ∃ i, GreenLogarithm.dot e (Z i) ≠ 0) :
    Submodule.span ℝ (range Z) = ⊤ := by
  obtain ⟨i, j, hij⟩ := exists_pair_of_directional_detection Z h
  exact span_eq_top_of_pair_mem _ (Submodule.subset_span (mem_range_self i))
    (Submodule.subset_span (mem_range_self j)) hij

end FlowAnalysis.PlanarDualSpanning
