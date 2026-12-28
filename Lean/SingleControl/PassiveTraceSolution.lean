module
public import SingleControl.PassiveTraceLoad
import Mathlib.Tactic.Ring

/-! Existence in the closed-domain classical sense for independent
smooth drift amplitude and smooth scalar boundary lift. -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Passive
open SingleControl.AppendixWall (smooth_slice smooth_time smooth_space)
open Planar.WallData (read read_ae)
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {Y : Plane → Plane} {M : Scalar Ω →L[ℝ] H Ω}
  {V₀ : H Ω} {s : Slot} {u g : Flow} {α : ℝ → ℝ} {T t : ℝ}

structure Solution (Ω : Set Plane) (T : ℝ) (M : Scalar Ω →L[ℝ] H Ω)
    (Y : Plane → Plane) (α : ℝ → ℝ) (g : Flow) where
  Z : ℝ → Scalar Ω
  data : ∀ t, ⇑(Z t) =ᵐ[volume.restrict Ω] load Y α g t
  p : SmoothPath T M α Z
  u : Flow
  reduced : Reduced Ω T Y α (load Y α g) u
  represents : ∀ t ∈ Icc 0 T, ⇑(p.u t) =ᵐ[volume.restrict Ω] u t

theorem solve (dom : Domain Ω Γ) (hT : 0 < T) (m : Cone.Passive.Field M Y)
    (ha : ContDiff ℝ ∞ α) (hg : ContDiff ℝ ∞ (Function.uncurry g)) (h₀ : g =ᶠ[𝓝 0] 0) :
    Nonempty (Solution Ω T M Y α g) := by
  have h := load_smooth m.smooth ha hg
  have hf := load_flat dom T m.smooth ha hg h₀
  obtain ⟨p⟩ := smooth_path dom hT m.multiplier ha hf
  obtain ⟨v,hv,he⟩ := p.physical (F := load Y α g) dom hT m ha
    (sample_order dom h T) hf (fun t _ => ⟨(smooth_slice h t).continuous,sample_ae dom h t⟩)
  exact ⟨⟨_,sample_ae dom h,p,v,hv,he⟩⟩

theorem spatial_add {v w : Plane → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    fderiv ℝ (v+w) = fderiv ℝ v + fderiv ℝ w := by
  funext x
  exact fderiv_add (hv.differentiable (by simp) x) (hw.differentiable (by simp) x)

theorem laplace_add {v w : Plane → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (x : Plane) : laplace (v+w) x = laplace v x + laplace w x := by
  have hd := (hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hd' := (hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold laplace Pulse.Cartesian.Hess
  rw [spatial_add hv hw,fderiv_add hd hd']
  simp only [add_apply]
  ring

namespace Solution
variable (a : Solution Ω T M Y α g)

def value (t : ℝ) := a.u t + g t

theorem joint (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContinuousOn (Function.uncurry a.value) (Icc 0 T ×ˢ closure Ω) :=
  a.reduced.joint.add hg.continuous.continuousOn

theorem init (h₀ : g 0 = 0) {x : Plane} (hx : x ∈ closure Ω) : a.value 0 x = 0 := by
  rw [value,h₀,add_zero,a.reduced.init x hx]

theorem wall (ht : t ∈ Icc 0 T) {x : Plane} (hx : x ∈ frontier Ω) : a.value t x = g t x := by
  rw [value,Pi.add_apply,a.reduced.wall t ht x hx,zero_add]

theorem smooth (hg : ContDiff ℝ ∞ (Function.uncurry g)) (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ ∞ (a.value t) := (a.reduced.smooth t ht).add (smooth_slice hg t)

theorem equation (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (ht : t ∈ Ioo 0 T) {x : Plane} (hx : x ∈ Ω) :
    HasDerivAt (fun r => a.value r x)
      (laplace (a.value t) x - α t * fderiv ℝ (a.value t) x (Y x)) t := by
  have hu := a.reduced.smooth t ht
  have hw := smooth_slice hg t
  refine ((a.reduced.equation t ht x hx).add (smooth_time hg t x)).congr_deriv ?_
  unfold value load dt
  rw [laplace_add hu hw,spatial_add hu hw]
  simp only [Pi.add_apply,add_apply]
  ring

end Solution
end SingleControl.PassiveTrace
