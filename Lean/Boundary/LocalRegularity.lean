module
public import Boundary.Parametrization
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Patching local extensions at the wall

The interior values are fixed. At a point outside the open domain any value is
allowed, so the admissible values form a convex set at every point. A smooth
partition of unity therefore preserves the prescribed values.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Spatial Filter
open scoped Topology ContDiff Manifold

variable {Ω : Set Plane} {f : Plane → ℝ}

/-- Local extensions across the frontier give a single global extension.
At infinite order the same local extension must be smooth on a neighbourhood. -/
theorem global_of_local {n : ℕ∞} (ho : IsOpen Ω) (hi : ContDiffOn ℝ n f Ω)
    (hw : ∀ x ∈ frontier Ω, ∃ g : Plane → ℝ,
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n g y ∧ (y ∈ Ω → g y = f y)) :
    ∃ g : Plane → ℝ, ContDiff ℝ n g ∧ EqOn g f Ω := by
  let t : Plane → Set ℝ := fun x ↦ {r | x ∈ Ω → r = f x}
  have ht (x) : Convex ℝ (t x) := (convex_singleton (f x)).setOfPred_const_imp
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Plane) (n := n) ht
    (by
      intro x
      by_cases hx : x ∈ Ω
      · exact ⟨Ω, ho.mem_nhds hx, f, hi.contMDiffOn, fun _ _ _ ↦ rfl⟩
      by_cases hc : x ∈ closure Ω
      · obtain ⟨g, hg⟩ := hw x ⟨hc, fun hi ↦ hx (interior_subset hi)⟩
        refine ⟨_, hg, g, ?_, fun _ hy ↦ hy.2⟩
        exact ContDiffOn.contMDiffOn fun y hy ↦ hy.1.contDiffWithinAt
      · exact ⟨(closure Ω)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hc, fun _ ↦ 0,
          contMDiffOn_const, fun _ hy h ↦ (hy (subset_closure h)).elim⟩)
  exact ⟨g, g.contMDiff.contDiff, fun x hx ↦ hg x hx⟩

/-- For a finite order it suffices to have the stipulated regularity at each
frontier point, since this condition persists on a neighbourhood. -/
theorem global_of_local_finite {n : ℕ} (ho : IsOpen Ω) (hi : ContDiffOn ℝ n f Ω)
    (hw : ∀ x ∈ frontier Ω, ∃ g : Plane → ℝ,
      ContDiffAt ℝ n g x ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω → g y = f y) :
    ∃ g : Plane → ℝ, ContDiff ℝ n g ∧ EqOn g f Ω := by
  apply global_of_local (n := n) ho hi
  intro x hx
  obtain ⟨g, hg, he⟩ := hw x hx
  exact ⟨g, (hg.eventually (by simp)).and he⟩

end LocalizedBoundary
