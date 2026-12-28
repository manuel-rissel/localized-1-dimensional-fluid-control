module
public import SingleControl.ConeSegmentFlux
public import SingleControl.Evolution
public import Boundary.ControlledScalar

/-! # A controlled segment solves the rough equation -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 720000
open Planar.ArcControl
variable [pa : GatePair]
variable {Ω Γ Γ' : Set Plane} {c : Arcs Ω Γ} {h : Domain Ω Γ}
  {d : Chart Ω Γ'} {w : HarmonicLifts d} {j : TraceLifts w}
  {ν K T M s D : ℝ} {F Z : ℝ → H Ω} {x : X Ω}
  {α β : ℝ → ℝ} {g : Signals c D} {l : VelocityInterpolation Ω K}

theorem segment_velocity (a : ScalarSegment j ν s T F x α β)
    (h : Domain Ω Γ) (t : ℝ) :
    (j.motion α β a.z t).val 0 = recovered h (totalCurl a) t + liftBackground j α β t := by
  rw [add_comm]
  rfl

theorem segment_strong (a : ScalarSegment j ν s (s+D) F x α β) (ha : a.graphBound)
    (h : Domain Ω Γ) (hD : 0 < D) (hα : Continuous α) (hβ : Continuous β)
    (hf : MemLp F 2 (volume.restrict (Icc s (s+D))))
    (ht : ∀ᵐ r ∂time D, WallGreen c (β (s+r) • j.scalar.value)
      (β (s+r) • liftGradient j) (g r)) :
    ∃ R, StrongFlux h ν (fun t => liftBackground j α β (s+t))
      (fun t => F (s+t)) g (fun t => totalCurl a (s+t)) R := by
  obtain ⟨V,P,hV,hg,hP,hi,he⟩ := segment_balance a ha (lt_add_of_pos_right _ hD) hα hβ hf
  have hm : MapsTo (fun r => s+r) (Icc 0 D) (Icc s (s+D)) :=
    fun _ hr => ⟨le_add_of_nonneg_right hr.1,add_le_add_right hr.2 _⟩
  have hc : ContinuousOn (totalCurl a) (Icc s (s+D)) :=
    a.continuous.add (hβ.smul continuous_const).continuousOn
  have hμ := shift_preserves s D
  refine ⟨fun t => V (s+t),hc.comp (continuous_const.add continuous_id).continuousOn hm,
    hV.comp_measurePreserving hμ,?_,fun t => P (s+t),?_,hi.comp_measurePreserving hμ,?_⟩
  · filter_upwards [ht,hμ.quasiMeasurePreserving.ae hg] with r hr hr'
    refine hr.change ?_
    rw [totalCurl,add_sub_cancel_right]
    exact hr'
  · filter_upwards [hμ.quasiMeasurePreserving.ae hP] with r hr
    filter_upwards [hr,Lp.coeFn_add (recovered h (totalCurl a) (s+r))
      (liftBackground j α β (s+r))] with y hy hy'
    exact hy.trans (by rw [segment_velocity a h,hy',Pi.add_apply]; rfl)
  intro q t ht'
  dsimp only
  rw [add_zero,intervalIntegral.integral_comp_add_left
    (fun r => P r - ν • V r + turnField Ω (F r)) s,add_zero]
  exact he q _ (hm ht')

theorem segment_solution (a : ScalarSegment j ν s (s+D) F x α β) (ha : a.graphBound)
    (h : Domain Ω Γ) (hD : 0 < D) (hα : Continuous α) (hβ : Continuous β)
    (hf : MemLp F 2 (volume.restrict (Icc s (s+D))))
    (ht : ∀ᵐ r ∂time D, WallGreen c (β (s+r) • j.scalar.value)
      (β (s+r) • liftGradient j) (g r))
    (hz : Velocity D M (fun t => liftBackground j α β (s+t))) (h₀ : β s = 0)
    (l : VelocityInterpolation Ω K)
    {f : Lp (H Ω) 2 (time D)} (hf' : ⇑f =ᵐ[time D] fun t => F (s+t)) :
    ∃ v : V Ω D, Solution l ν (val Ω x) (fun t => liftBackground j α β (s+t))
      f (wallSignal h c D g) v (fun t => recovered h (totalCurl a) (s+t)) := by
  refine (segment_strong a ha h hD hα hβ hf ht).elim ?_
  intro R hr
  refine (hr.rough l hf' hz).elim ?_
  intro v hv
  have he : recovered h (fun t => totalCurl a (s+t)) 0 = val Ω x := by
    rw [recovered,add_zero,totalCurl,h₀,zero_smul,add_zero,a.initial,reconstruction_curl]
  exact ⟨v,he ▸ hv.2⟩
end SingleControl.Cone.Rough
