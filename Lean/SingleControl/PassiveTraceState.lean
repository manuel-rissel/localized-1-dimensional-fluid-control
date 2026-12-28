module
public import SingleControl.PassiveTraceSolution

/-! The physical scalar and gradient, with the classical wall value
and its zero-trace Dirichlet remainder. -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Passive
open SingleControl.AppendixWall (smooth_slice smooth_time smooth_space)
open Planar.WallData (read read_ae)
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {Y : Plane → Plane} {M : Scalar Ω →L[ℝ] H Ω}
  {V₀ : H Ω} {s : Slot} {u g : Flow} {α : ℝ → ℝ} {T t : ℝ}
local notation "μ" => volume.restrict Ω
namespace Solution
variable (a : Solution Ω T M Y α g) (dom : Domain Ω Γ)
  (hg : ContDiff ℝ ∞ (Function.uncurry g))

def state (t : ℝ) := a.p.u t + sample dom hg t

def gradState (t : ℝ) := a.p.G t + read dom (smooth_gradient (smooth_slice hg t)).continuous

theorem state_ae (ht : t ∈ Icc 0 T) : ⇑(a.state dom hg t) =ᵐ[μ] a.value t :=
  (Lp.coeFn_add _ _).trans ((a.represents t ht).add (sample_ae dom hg t))

theorem state_cont : ContinuousOn (a.state dom hg) (Icc 0 T) :=
  (a.p.flat_u 0).base.1.add (sample_smooth dom hg).continuous.continuousOn

theorem gradState_cont : ContinuousOn (a.gradState dom hg) (Icc 0 T) :=
  (a.p.flat_G 0).base.1.add
    (Planar.WallData.joint_read dom (fun t => (smooth_gradient (smooth_slice hg t)).continuous)
      (gradMap.continuous.comp (smooth_space hg))).continuousOn

theorem state_zero (h₀ : g 0 = 0) : a.state dom hg 0 = 0 := by
  rw [state,(a.p.flat_u 0).base.2,sample_zero dom hg h₀,add_zero]

theorem graph (ht : t ∈ Icc 0 T) :
    DirichletGraph (a.state dom hg t - sample dom hg t)
      (a.gradState dom hg t - read dom (smooth_gradient (smooth_slice hg t)).continuous) := by
  rw [state,gradState,add_sub_cancel_right,add_sub_cancel_right]
  exact (a.p.poisson _ ht).graph

theorem gradState_ae (ht : t ∈ Ioo 0 T) :
    ⇑(a.gradState dom hg t) =ᵐ[μ] Spatial.gradient (a.value t) := by
  have ht' := Ioo_subset_Icc_self ht
  have h₁ := (a.p.poisson t ht').graph.zeroTrace.classical dom.isOpen dom.bounded
      (a.reduced.smooth t ht) (a.represents t ht')
  have h₂ := read_ae dom (smooth_gradient (smooth_slice hg t)).continuous
  refine ((Lp.coeFn_add _ _).trans (h₁.add h₂)).trans ?_
  filter_upwards with x
  change gradMap (fderiv ℝ (a.u t) x) + gradMap (fderiv ℝ (g t) x) =
    gradMap (fderiv ℝ (a.value t) x)
  rw [value,spatial_add (a.reduced.smooth _ ht) (smooth_slice hg t),Pi.add_apply,map_add]

theorem state_time (ht : t ∈ Ioo 0 T) :
    HasDerivAt (a.state dom hg) (a.p.v t + sample dom (dt_smooth hg) t) t :=
  (a.p.time _ ht).add (sample_derivative dom hg t)

end Solution
end SingleControl.PassiveTrace
