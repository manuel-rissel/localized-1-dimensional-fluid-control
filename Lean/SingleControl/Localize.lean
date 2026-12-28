module
public import SingleControl.LocalChart

/-! # Existence of a coordinate adapted to any prescribed open wall patch -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open Set Metric Filter
open scoped Topology ContDiff

variable {Ω Γ E : Set Plane}

theorem localize (dom : Domain Ω Γ) (ho : IsOpen E) (ha : (frontier Ω ∩ E).Nonempty) :
    Nonempty (Local Ω E) := by
  obtain ⟨ξ,hξ,hE⟩ := ha
  obtain ⟨d⟩ := disc dom
  obtain ⟨b⟩ := flat
  obtain ⟨V,hV,h1,hI,hN⟩ := b.near
  let a := d.value ξ
  have ha : ‖a‖ = 1 := d.wall ξ hξ
  have hd : IsCompact (d.value '' (closure Ω \ E)) :=
    (dom.bounded.isCompact_closure.diff ho).image d.smooth_value.continuous
  have he : a ∉ d.value '' (closure Ω \ E) := by
    rintro ⟨x,hx,h⟩
    exact hx.2 ((d.injective hx.1 hξ.1 h).symm ▸ hE)
  obtain ⟨r,hr,hs⟩ := focus_uniform ha hd he hV h1
  let j := focus a r ∘ d.value
  let q := b.B ∘ j
  have hj (x : Plane) (hx : x ∈ closure Ω) : ContDiffAt ℝ ∞ j x :=
    (focus_smooth ha hr (d.bound x hx)).comp x d.smooth_value.contDiffAt
  have hi (x : Plane) (hx : x ∈ Ω) : j x ∈ ball (0:ℂ) 1 :=
    mem_ball_zero_iff.mpr (focus_interior ha hr
      (mem_ball_zero_iff.mp (d.inside (mem_image_of_mem plane.symm hx))))
  have hm (x : Plane) (hx : x ∈ closure Ω \ E) : j x ∈ V :=
    hs (mem_image_of_mem d.value hx)
  obtain ⟨c,hc,heq,hder⟩ := smooth_complex dom (q := q) fun x hx =>
    b.smooth.contDiffAt.comp x (hj x hx)
  refine ⟨⟨c,hc,?_,?_,?_,?_,?_⟩⟩
  · have hz : DifferentiableOn ℂ (j ∘ plane) (plane ⁻¹' Ω) := by
      intro z hz
      exact (focus_holo ha hr (d.bound (plane z) (subset_closure hz))).comp_differentiableWithinAt
        z (d.holo_value z hz)
    exact (b.holo.comp hz (fun z hz => hi (plane z) hz)).congr
      (fun z hz => heq (subset_closure hz))
  · intro x hx
    rw [heq (subset_closure hx)]
    exact b.pos _ (hi _ hx)
  · intro x hx he'
    rw [heq hx.1]
    exact b.zero _ (mem_sphere_zero_iff_norm.mpr (focus_sphere ha hr (d.wall _ hx)))
      (hN _ (hm x ⟨hx.1,he'⟩)).1.le
  · intro x hx y hy h
    rw [heq hx.1,heq hy.1] at h
    apply d.injective hx.1 hy.1
    exact focus_injective ha hr (mem_closedBall_zero_iff.mpr (d.bound x hx.1))
      (mem_closedBall_zero_iff.mpr (d.bound y hy.1)) (hI (hm x hx) (hm y hy) h)
  · intro x hx
    rw [hder hx.1]
    have hr' := focus_regular ha hr (d.bound x hx.1)
    have hj' : Function.Injective (fderiv ℝ j x) := by
      rw [show j = focus a r ∘ d.value from rfl,fderiv_comp _
        ((focus_smooth ha hr (d.bound x hx.1)).differentiableAt (by simp))
        (d.smooth_value.differentiable (by simp) x)]
      exact hr'.comp (d.regular_value x hx.1)
    rw [show q = b.B ∘ j from rfl,fderiv_comp _ (b.smooth.differentiable (by simp) _)
      ((hj x hx.1).differentiableAt (by simp))]
    exact (hN _ (hm x hx)).2.comp hj'

end SingleControl.Chart
