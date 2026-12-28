module
public import SingleControl.RegularDisc
public import SingleControl.FocusUniform
public import SingleControl.ChartSpan

/-! # A localized system of holomorphic coordinates

The imaginary part vanishes outside the specified neighbourhood of
a wall point. Injectivity is required only off that neighbourhood.
-/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open Set Metric Filter Planar.Linearised.Wall.Sobolev
open scoped Topology ContDiff

structure Local (Ω E : Set Plane) where
  c : Plane → ℂ
  smooth : ContDiff ℝ ∞ c
  holo : DifferentiableOn ℂ (c ∘ plane) (plane ⁻¹' Ω)
  positive : ∀ x ∈ Ω, 0 < (c x).im
  zero : ∀ x ∈ frontier Ω, x ∉ E → (c x).im = 0
  injective : InjOn c (closure Ω \ E)
  regular : ∀ x ∈ closure Ω \ E, Function.Injective (fderiv ℝ c x)

variable {Ω Γ E : Set Plane} {a : ℂ} {r : ℝ}

theorem smooth_complex (h : Domain Ω Γ) {q : Plane → ℂ}
    (hs : ∀ x ∈ closure Ω, ContDiffAt ℝ ∞ q x) :
    ∃ c, ContDiff ℝ ∞ c ∧ EqOn c q (closure Ω) ∧
      EqOn (fderiv ℝ c) (fderiv ℝ q) (closure Ω) := by
  have hq : ContDiffOn ℝ ∞ (plane ∘ q) (closure Ω) :=
    plane.contDiff.comp_contDiffOn fun x hx => (hs x hx).contDiffWithinAt
  obtain ⟨u,hu⟩ := smooth_slice h hq.fst
  obtain ⟨v,hv⟩ := smooth_slice h hq.snd
  let c := plane.symm ∘ fun x => (u.val x,v.val x)
  have hc : ContDiff ℝ ∞ c := plane.symm.contDiff.comp ((smooth u).prodMk (smooth v))
  have he : EqOn c q (closure Ω) := by
    intro x hx
    exact (congrArg plane.symm (Prod.ext (hu hx) (hv hx))).trans (plane.symm_apply_apply _)
  exact ⟨c,hc,he,SingleControl.Bracket.same_derivative (unique_wall h)
    (fun x _ => hc.differentiable (by simp) x) (fun x hx =>
      (hs x hx).differentiableAt (by simp)) he⟩

def Disc.value (d : Disc Ω) := d.F ∘ plane.symm

theorem Disc.bound (d : Disc Ω) (x : Plane) (hx : x ∈ closure Ω) :
    ‖d.value x‖ ≤ 1 := by
  by_cases hx' : x ∈ Ω
  · exact (mem_ball_zero_iff.mp (d.inside (mem_image_of_mem plane.symm hx'))).le
  · exact (d.wall x ⟨hx,fun h => hx' (interior_subset h)⟩).le

theorem Disc.smooth_value (d : Disc Ω) : ContDiff ℝ ∞ d.value :=
  d.smooth.comp plane.symm.contDiff

theorem Disc.regular_value (d : Disc Ω) (x : Plane) (hx : x ∈ closure Ω) :
    Function.Injective (fderiv ℝ d.value x) := by
  rw [Disc.value,fderiv_comp _ (d.smooth.differentiable (by simp) _) (plane.symm.differentiable _),
    plane.symm.hasFDerivAt.fderiv]
  exact (d.regular _ hx).comp plane.symm.injective

theorem Disc.holo_value (d : Disc Ω) :
    DifferentiableOn ℂ (d.value ∘ plane) (plane ⁻¹' Ω) := by
  have he : d.value ∘ plane = d.F := by
    funext z
    simp only [Disc.value, Function.comp_apply,plane.symm_apply_apply]
  rw [he]
  exact d.analytic.mono fun z hz => ⟨plane z,hz,plane.symm_apply_apply _⟩

end SingleControl.Chart
