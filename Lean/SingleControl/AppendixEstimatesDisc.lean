module
public import SingleControl.LocalChart
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Global range of the smooth disc coordinate, including its boundary values. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open scoped Topology ContDiff
variable {Ω Γ : Set Plane}

theorem disc_open (dom : Domain Ω Γ) (d : SingleControl.Chart.Disc Ω) :
    IsOpen (d.value '' Ω) := by
  rw [SingleControl.Chart.Disc.value,Set.image_comp]
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,⟨x,hx,rfl⟩,rfl⟩
  let L := fderiv ℝ d.F (plane.symm x)
  have hi : Function.Injective L.toLinearMap := d.regular _ (subset_closure hx)
  let I : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hh : HasStrictFDerivAt d.F I.toContinuousLinearMap (plane.symm x) :=
    d.smooth.hasStrictFDerivAt (by simp)
  rw [← hh.map_nhds_eq_of_equiv]
  exact image_mem_map ((plane.symm.toHomeomorph.isOpen_image.mpr dom.isOpen).mem_nhds
    (mem_image_of_mem _ hx))

theorem disc_bijective (dom : Domain Ω Γ) (d : SingleControl.Chart.Disc Ω) :
    BijOn d.value Ω (ball 0 1) ∧ BijOn d.value (frontier Ω) (sphere 0 1) := by
  have hm : MapsTo d.value Ω (ball 0 1) := fun _ hx => d.inside (mem_image_of_mem _ hx)
  have hc := (dom.bounded.isCompact_closure.image d.smooth_value.continuous).isClosed
  have h : ball (0:ℂ) 1 ⊆ d.value '' Ω ∪ (d.value '' closure Ω)ᶜ := by
    intro z hz
    by_cases he : z ∈ d.value '' closure Ω
    · obtain ⟨x,hx,rfl⟩ := he
      left
      refine ⟨x,?_,rfl⟩
      by_contra hx'
      exact (mem_ball_zero_iff.mp hz).ne (d.wall _ ⟨hx,fun hy => hx' (interior_subset hy)⟩)
    exact Or.inr he
  obtain ⟨x,hx⟩ := dom.nonempty
  have hi : SurjOn d.value Ω (ball 0 1) :=
    (convex_ball (0:ℂ) 1).isPreconnected.subset_left_of_subset_union (disc_open dom d)
      hc.isOpen_compl (disjoint_compl_right.mono_left (image_mono subset_closure)) h
      ⟨d.value x,hm hx,mem_image_of_mem _ hx⟩
  refine ⟨⟨hm,d.injective.mono subset_closure,hi⟩,
    ⟨fun y hy => mem_sphere_zero_iff_norm.mpr (d.wall y hy),
      d.injective.mono frontier_subset_closure,?_⟩⟩
  intro z hz
  have hs : z ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hz
  obtain ⟨y,hy,rfl⟩ := closure_minimal
    (hi.trans (image_mono subset_closure) : ball 0 1 ⊆ d.value '' closure Ω) hc hs
  exact ⟨y,⟨hy,fun hy' => (mem_ball_zero_iff.mp (hm (interior_subset hy'))).ne
    (mem_sphere_zero_iff_norm.mp hz)⟩,rfl⟩

end SingleControl.AppendixEstimates
