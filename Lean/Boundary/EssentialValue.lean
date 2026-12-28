module
public import Boundary.Spatial

/-!
# Pointwise recovery of local essential bounds

Use a countable basis in the product of space and value. Outside one
null set the graph avoids every basic open set whose preimage is null.
This works simultaneously for all centers, bounds and neighborhoods,
without any measurability assumption on the representative.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter TopologicalSpace
open scoped Topology

theorem essential_value (Ω : Set Plane) (f : Plane → ℝ) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ (a b : ℝ) (U : Set Plane), U ∈ 𝓝 x →
      (∀ᵐ y ∂volume.restrict Ω, y ∈ U → |f y - a| ≤ b) → |f x - a| ≤ b := by
  have h : ∀ᵐ x ∂volume.restrict Ω, ∀ V : countableBasis (Plane × ℝ),
      (∀ᵐ y ∂volume.restrict Ω, (y,f y) ∉ V.val) → (x,f x) ∉ V.val :=
    ae_all_iff.mpr fun _ => eventually_imp_distrib_left.mpr id
  filter_upwards [h] with x hx
  intro a b U hu he
  by_contra! hn
  have hv : {r : ℝ | b < |r - a|} ∈ 𝓝 (f x) :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).mem_nhds hn
  obtain ⟨V,hV,hxV,hsub⟩ := (isBasis_countableBasis _).mem_nhds_iff.mp (prod_mem_nhds hu hv)
  refine hx ⟨V,hV⟩ ?_ hxV
  filter_upwards [he] with y hy
  intro hyV
  exact (hy (hsub hyV).1).not_gt (hsub hyV).2

end LocalizedBoundary
