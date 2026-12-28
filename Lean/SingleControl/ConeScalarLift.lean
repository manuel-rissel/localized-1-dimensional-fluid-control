module
public import SingleControl.ConeSegmentSolution
public import SingleControl.Evolution
public import Boundary.ControlledScalar

/-! # The single-profile harmonic and vorticity lifts -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 720000
open Planar.ArcControl Planar.InletProof
variable [pa : GatePair]
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {h : Domain Ω Γ}
  {d : Chart Ω (frontier Ω)} {w : HarmonicLifts d} {j : TraceLifts w}
  {ν K T M s D : ℝ} {F Z : ℝ → H Ω} {x : X Ω}
  {α β φ : ℝ → ℝ} {g : Signals c D} {l : VelocityInterpolation Ω K}

def oneLift (j : TraceLifts w) : H Ω := (2/3:ℝ) • j.velocity.second.val 0

theorem scaled_velocity (j : TraceLifts w) (α : ℝ → ℝ) (t : ℝ) :
    liftBackground j (fun _ => 0) (Wall.scale α) t = α t • oneLift j := by
  rw [liftBackground,Wall.scale,oneLift,smul_smul,mul_comm,zero_smul,zero_add]

theorem lift_smooth (j : TraceLifts w) :
    ∃ Y : Plane → Vec, ContDiff ℝ ∞ Y ∧ ⇑(oneLift j) =ᵐ[volume.restrict Ω] Y := by
  let Y := vectorEquiv ∘ Extension.field (w.first.second w.mean.meanStream).ψ
  have hy : ContDiff ℝ ∞ Y :=
    vectorEquiv.contDiff.comp (Extension.field_smooth (w.first.second w.mean.meanStream).smooth)
  refine ⟨(2/3:ℝ) • Y,hy.const_smul (2/3:ℝ),?_⟩
  filter_upwards [j.second_ae,Lp.coeFn_smul (2/3:ℝ) (j.velocity.second.val 0)] with x hx he
  exact he.trans (congrArg ((2/3:ℝ) • ·) hx)

theorem scaled_bounded (j : TraceLifts w) (hα : Continuous α) (s D : ℝ) :
    ∃ M ≥ 0, Velocity D M (fun t => liftBackground j (fun _ => 0) (Wall.scale α) (s+t)) := by
  obtain ⟨Y,hY,he⟩ := lift_smooth j
  obtain ⟨C,hC⟩ := w.mean.dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    hY.continuous.continuousOn
  have hc : Continuous (fun t => α (s+t)) := hα.comp (continuous_const.add continuous_id)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 D))
  simp only [scaled_velocity]
  refine ⟨max B 0 * max C 0,mul_nonneg (le_max_right _ _) (le_max_right _ _),
    (hc.smul continuous_const).aestronglyMeasurable,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  filter_upwards [Lp.coeFn_smul (α (s+t)) (oneLift j),he,
    ae_restrict_mem w.mean.dom.isOpen.measurableSet] with x h₁ h₂ h₃
  rw [h₁,Pi.smul_apply,h₂,norm_smul]
  exact mul_le_mul ((hB t ht).trans (le_max_left _ _))
    ((hC x (subset_closure h₃)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

theorem lift_green (j : TraceLifts w) (hd : c.Aligned d)
    (hφ : SingleControl.Inlet.Trace c φ) (he : GatePair.trace = Planar.InletProof.pull c ((3/2:ℝ) • φ))
    (α : ℝ → ℝ) (t : ℝ) {q : BoundaryData c}
    (hq : ⇑q =ᵐ[Inlet.ds c] fun y => α t * φ y) :
    WallGreen c (Wall.scale α t • j.scalar.value) (Wall.scale α t • liftGradient j) q := by
  intro i ψ hψ hk
  let b := Wall.scale α t
  have hv := j.scalar.trace b i ψ hψ hk
  have hn : ContDiff ℝ ∞ (fun z => c.n z i) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).contDiff.comp c.regular
  have hs := (Wall.on_arcs hφ).scale (α t)
  have hi := hs.weighted (fun z => ψ (c.ξ z) * c.n z i)
    (fun z => ψ (d.ξ z) * d.n z i) ((hψ.comp c.smooth).mul hn)
    (fun z hz => by rw [hd.inlet z (Ioo_subset_Icc_self hz),hd.normal z (Ioo_subset_Icc_self hz)])
    (fun z hz => by
      right
      have ho : c.outletPos z ∉ Ioo 0 c.L :=
        fun hm => by linarith [hm.2,(c.outlet_iff.mpr hz).1,c.gap]
      simp [hφ.off _ ho])
  refine Eq.trans ?_ (hv.trans (Eq.trans ?_ (hi.trans ?_)))
  · apply integral_congr_ae
    filter_upwards [j.scalar.grad_ae i,gradTest_ae Ω _ j.scalar.smooth j.scalar.compact,
      Lp.coeFn_smul b (j.scalar.grad i),Lp.coeFn_smul b (liftGradient j)] with x h₀ h₁ h₂ h₃
    have hd' : liftGradient j x i = fderiv ℝ j.scalar.ζ x (axis i) := by
      change liftGradient j x = _ at h₁
      rw [h₁]
      fin_cases i <;> simp [Spatial.gradient,axis]
    change _ + (b • liftGradient j : H Ω) x i * ψ x = _ + (b • j.scalar.grad i : Scalar Ω) x * ψ x
    rw [h₂,h₃,Pi.smul_apply,Pi.smul_apply,PiLp.smul_apply,hd',h₀]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    simp only [b,Wall.scale,he,map_smul,Pi.smul_apply,smul_eq_mul]
    ring
  · apply integral_congr_ae
    filter_upwards [hq] with y hy
    rw [hy]
    rfl
end SingleControl.Cone.Rough
