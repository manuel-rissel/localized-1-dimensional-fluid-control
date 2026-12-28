module
public import SingleControl.PassiveTraceState
import Mathlib.Tactic.Ring

/-! Flux identity with the independent scalar signal restored. -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Passive
open SingleControl.AppendixWall (smooth_slice smooth_time smooth_space)
open Planar.WallData (read read_ae)
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {Y : Plane → Plane} {M : Scalar Ω →L[ℝ] H Ω}
  {V₀ : H Ω} {s : Slot} {u g : Flow} {α : ℝ → ℝ} {T t : ℝ}
namespace Solution
variable (a : Solution Ω T M Y α g) (dom : Domain Ω Γ)
  (hg : ContDiff ℝ ∞ (Function.uncurry g))

theorem rate (m : Cone.Passive.Field M Y) (ht : t ∈ Icc 0 T) (v : TestSpace Ω) :
    ⟪v.val,a.p.v t + sample dom (dt_smooth hg) t⟫_ℝ =
      ⟪testGrad Ω v,α t • M (a.state dom hg t) - a.gradState dom hg t⟫_ℝ := by
  have hj := smooth_slice hg t
  have hb := smooth_laplace hj
  have hc := (hj.fderiv_right (m := ∞) (by simp)).clm_apply m.smooth
  let d := sample dom (dt_smooth hg) t
  let z := sample dom hg t
  let G := read dom (smooth_gradient hj).continuous
  let b := read dom hb.continuous
  let c := read dom hc.continuous
  have he : a.Z t = d - b + α t • c := by
    apply Lp.ext
    filter_upwards [a.data t,sample_ae dom (dt_smooth hg) t,read_ae dom hb.continuous,
      read_ae dom hc.continuous,Lp.coeFn_add (d-b) (α t • c),Lp.coeFn_sub d b,
      Lp.coeFn_smul (α t) c] with x hu hd hb hc hr hs hv
    rw [hu,hr,Pi.add_apply,hs,Pi.sub_apply,hv,Pi.smul_apply,show d x = _ from hd,
      show b x = _ from hb,show c x = _ from hc]
    rfl
  have h₁ : ⟪testGrad Ω v,G⟫_ℝ = -⟪v.val,b⟫_ℝ :=
    smooth_ibp hj (read_ae _ _) (read_ae _ _) v
  have h₂ : ⟪testGrad Ω v,M z⟫_ℝ = -⟪v.val,c⟫_ℝ :=
    smooth_advection dom m hj (sample_ae dom hg t) (read_ae _ _) v
  have hp := a.p.poisson t ht
  change ⟪v.val,a.p.v t + d⟫_ℝ =
    ⟪testGrad Ω v,α t • M (a.p.u t + z) - (a.p.G t + G)⟫_ℝ
  simp only [map_add,inner_add_right,inner_sub_right,real_inner_smul_right,
    transport_test m.multiplier hp.graph,h₁,h₂,hp.equation v,he]
  ring

end Solution
end SingleControl.PassiveTrace
