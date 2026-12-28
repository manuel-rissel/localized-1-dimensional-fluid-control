module
public import SingleControl.ConeHeatIntegration

/-! # The lifted variational trajectory and its exact wall contribution -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {z r : Scalar Ω} {D Y₀ : H Ω}
variable {T t : ℝ} {α : ℝ → ℝ}

namespace Lifted
variable (a : Lifted Ω T M Y α ζ) (h : Domain Ω Γ) (hζ : ContDiff ℝ ∞ ζ)

def state (t : ℝ) : Scalar Ω := a.p.u t + α t • read h hζ.continuous

def gradState (t : ℝ) : H Ω := a.p.G t + α t • read h (smooth_gradient hζ).continuous

theorem state_ae (ht : t ∈ Icc 0 T) :
    ⇑(a.state h hζ t) =ᵐ[volume.restrict Ω] a.value t := by
  filter_upwards [a.represents t ht,read_ae h hζ.continuous,
    Lp.coeFn_add (a.p.u t) (α t • read h hζ.continuous),
    Lp.coeFn_smul (α t) (read h hζ.continuous)] with x hi hz ha hs
  simp only [state,value,ha,Pi.add_apply,hi,hs,Pi.smul_apply,hz,smul_eq_mul]

theorem state_cont (ha : Continuous α) : ContinuousOn (a.state h hζ) (Icc 0 T) :=
  (a.p.flat_u 0).base.1.add (ha.continuousOn.smul continuousOn_const)

theorem gradState_cont (ha : Continuous α) : ContinuousOn (a.gradState h hζ) (Icc 0 T) :=
  (a.p.flat_G 0).base.1.add (ha.continuousOn.smul continuousOn_const)

theorem state_zero (h₀ : α 0 = 0) : a.state h hζ 0 = 0 := by
  rw [state,(a.p.flat_u 0).base.2,h₀,zero_smul,add_zero]

theorem gradState_ae (ht : t ∈ Ioo 0 T) :
    ⇑(a.gradState h hζ t) =ᵐ[volume.restrict Ω] Spatial.gradient (a.value t) := by
  have ht' := Ioo_subset_Icc_self ht
  have hg := (a.p.poisson t ht').graph.zeroTrace.classical h.isOpen h.bounded
      (a.reduced.smooth t ht) (a.represents t ht')
  let D := read h (smooth_gradient hζ).continuous
  filter_upwards [hg,read_ae h (smooth_gradient hζ).continuous,
    Lp.coeFn_add (a.p.G t) (α t • D),Lp.coeFn_smul (α t) D] with x hi hz ha hs
  have hd := (((a.reduced.smooth t ht).differentiable (by simp) x).hasFDerivAt.add
    ((hζ.differentiable (by simp) x).hasFDerivAt.const_smul (α t))).fderiv
  change fderiv ℝ (a.value t) x = _ at hd
  change (a.p.G t + α t • D : H Ω) x = _
  rw [ha,Pi.add_apply,hi,hs,Pi.smul_apply,show D x = _ from hz]
  simp [Spatial.gradient,hd,add_smul,smul_smul]
  abel

theorem test_rate (ha : Field M Y) (ht : t ∈ Icc 0 T) (v : TestSpace Ω) :
    ⟪v.val,a.p.v t + deriv α t • read h hζ.continuous⟫_ℝ =
      ⟪testGrad Ω v,α t • M (a.state h hζ t) - a.gradState h hζ t⟫_ℝ := by
  have hb := smooth_laplace hζ
  have hc := (hζ.fderiv_right (m := ∞) (by simp)).clm_apply ha.smooth
  let z := read h hζ.continuous
  let G := read h (smooth_gradient hζ).continuous
  let b := read h hb.continuous
  let c := read h hc.continuous
  have he : a.Z t = deriv α t • z + -α t • b + (α t * α t) • c := by
    apply Lp.ext
    filter_upwards [a.data t,read_ae h hζ.continuous,read_ae h hb.continuous,
      read_ae h hc.continuous,Lp.coeFn_add (deriv α t • z + -α t • b) ((α t * α t) • c),
      Lp.coeFn_add (deriv α t • z) (-α t • b),Lp.coeFn_smul (deriv α t) z,
      Lp.coeFn_smul (-α t) b,Lp.coeFn_smul (α t * α t) c] with x hu hz hb hc hr hs ht he hd
    rw [hu,hr,Pi.add_apply,hs,Pi.add_apply,ht,he,hd,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
      show z x = _ from hz,show b x = _ from hb,show c x = _ from hc]
    rfl
  have h₁ : ⟪testGrad Ω v,G⟫_ℝ = -⟪v.val,b⟫_ℝ :=
    smooth_ibp hζ (read_ae _ _) (read_ae _ _) v
  have h₂ : ⟪testGrad Ω v,M z⟫_ℝ = -⟪v.val,c⟫_ℝ :=
    smooth_advection h ha hζ (read_ae _ _) (read_ae _ _) v
  have hp := a.p.poisson t ht
  change ⟪v.val,a.p.v t + deriv α t • z⟫_ℝ =
    ⟪testGrad Ω v,α t • M (a.p.u t + α t • z) - (a.p.G t + α t • G)⟫_ℝ
  simp only [map_add,map_smul,inner_add_right,inner_sub_right,real_inner_smul_right,
    transport_test ha.multiplier hp.graph,h₁,h₂,hp.equation v,he]
  ring

end Lifted

end SingleControl.Cone.Passive
