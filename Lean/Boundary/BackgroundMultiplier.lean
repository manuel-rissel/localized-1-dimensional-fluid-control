module
public import Boundary.Background
public import Boundary.BoundedMultiplier

/-!
# Multiplication by a smooth background velocity
-/
@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory

theorem Background.multiplier {Ω Γ : Set Plane} (q : Background Ω) (h : Domain Ω Γ) :
    ∃ M : Scalar Ω →L[ℝ] H Ω,
      ∀ z : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, M z x = z x • q.j.val 0 x := by
  obtain ⟨C,hC⟩ := h.bounded.isCompact_closure.exists_bound_of_continuousOn
    q.smooth.continuous.continuousOn
  apply bounded_multiplier (u := q.j.val 0)
  refine ⟨C,?_⟩
  filter_upwards [ae_restrict_mem h.isOpen.measurableSet,q.value] with x hx he
  rw [he]
  exact hC x (subset_closure hx)

end LocalizedBoundary
