module
public import Boundary.GradientLimit
public import Boundary.MultiplierGraph
public import Boundary.BoundedReconstruction

/-!
# Multiplication by the reconstructed velocity

Project an arbitrary vector field onto the gradient space before
recovering the stream function. This gives a bounded operator on the
whole ambient space, suitable for composition with a Bochner L² path.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory

theorem Domain.curl_multiplier {Ω Γ : Set Plane} (h : Domain Ω Γ) :
    ∃ M : H Ω →L[ℝ] (Scalar Ω →L[ℝ] H Ω), ∀ {z : Scalar Ω} {G : H Ω},
      DirichletGraph z G → ∀ v : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω,
        M G v x = v x • val Ω (reconstruction h.curl_bijective z) x := by
  obtain ⟨P,Q,hP,hQ⟩ := primitive_operator h
  let A := (val Ω).comp ((reconstruction h.curl_bijective).toContinuousLinearMap.comp P)
  obtain ⟨M,hM⟩ := multiplier_graph A (fun v => h.bounded_reconstruction (hQ v))
  refine ⟨M,?_⟩
  intro z G hg v
  have he : A G = val Ω (reconstruction h.curl_bijective z) := by
    simp [A,hP hg]
  rw [← he]
  exact hM G v

end LocalizedBoundary
