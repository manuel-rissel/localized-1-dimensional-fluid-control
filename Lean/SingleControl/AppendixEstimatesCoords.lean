module
public import SingleControl.AppendixEstimatesReal

/-! Smooth conformal coordinates with an arbitrary prescribed wall pole. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open scoped Topology ContDiff
variable {Ω Γ : Set Plane}

structure Coordinate (Ω : Set Plane) (a : Plane) where
  F : Plane → ℂ
  holomorphic : DifferentiableOn ℂ (F ∘ plane) (plane ⁻¹' Ω)
  interior : BijOn F Ω {z : ℂ | 0 < z.im}
  boundary : BijOn F (frontier Ω \ {a}) {z : ℂ | z.im = 0}
  injective : InjOn F (closure Ω \ {a})
  smooth : ∀ x ∈ closure Ω \ {a}, ContDiffAt ℝ ∞ F x
  regular : ∀ x ∈ closure Ω \ {a}, Function.Injective (fderiv ℝ F x)
  infinite : Tendsto (fun x => ‖F x‖) (𝓝[closure Ω \ {a}] a) atTop

theorem conformal (dom : Domain Ω Γ) {a : Plane} (ha : a ∈ frontier Ω) :
    Nonempty (Coordinate Ω a) := by
  obtain ⟨d⟩ := SingleControl.Chart.disc dom
  let w := d.value a
  have hw : ‖w‖ = 1 := d.wall a ha
  obtain ⟨hi,hb⟩ := disc_bijective dom d
  have hn (x : Plane) (hx : x ∈ closure Ω \ {a}) : d.value x ≠ w :=
    fun h => hx.2 (d.injective hx.1 (frontier_subset_closure ha) h)
  have hm : BijOn d.value (frontier Ω \ {a}) (sphere 0 1 \ {w}) := by
    refine ⟨fun x hx => ⟨hb.mapsTo hx.1,hn x ⟨frontier_subset_closure hx.1,hx.2⟩⟩,
      hb.injOn.mono sdiff_subset,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hb.surjOn hy.1
    exact ⟨x,⟨hx,fun he => hy.2 (congrArg d.value (show x = a from he))⟩,rfl⟩
  refine ⟨⟨uncayley w ∘ d.value,?_,(upper_bij hw).comp hi,(real_bij hw).comp hm,?_,?_,?_,?_⟩⟩
  · rw [Function.comp_assoc]
    refine DifferentiableOn.comp (t := ball (0:ℂ) 1) ?_ d.holo_value
      (fun _ hx => hi.mapsTo hx)
    intro y hy
    have hne : w - y ≠ 0 := sub_ne_zero.mpr fun he =>
      (mem_ball_zero_iff.mp hy).ne (he ▸ hw)
    unfold uncayley
    fun_prop (disch := assumption)
  · intro x hx y hy he
    exact d.injective hx.1 hy.1 ((recover hw (hn _ hx)).symm.trans
      ((congrArg (cayley w) he).trans (recover hw (hn _ hy))))
  · intro x hx
    exact (cayley_regular hw (hn x hx)).1.comp x d.smooth_value.contDiffAt
  · intro x hx
    obtain ⟨hc,hr⟩ := cayley_regular hw (hn x hx)
    rw [fderiv_comp _ (hc.differentiableAt (by simp)) (d.smooth_value.differentiable (by simp) x)]
    exact hr.comp (d.regular_value x hx.1)
  · apply (pole hw).comp
    refine tendsto_nhdsWithin_iff.mpr ⟨d.smooth_value.continuous.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using hn x hx

end SingleControl.AppendixEstimates
