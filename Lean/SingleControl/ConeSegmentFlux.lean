module
public import SingleControl.ConePhysicalRestart
public import SingleControl.Evolution
public import Boundary.ControlledScalar

/-! # Flux balance for the one-profile physical solver -/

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

def liftGradient (j : TraceLifts w) := gradTest Ω j.scalar.ζ j.scalar.smooth j.scalar.compact

def liftBackground (j : TraceLifts w) (α β : ℝ → ℝ) (t : ℝ) :=
  α t • j.velocity.first.val 0 + β t • j.velocity.second.val 0

def totalCurl (a : ScalarSegment j ν s T F x α β) (t : ℝ) :=
  a.z t + β t • j.scalar.value

private theorem scalar_graph (j : TraceLifts w) (b : ℝ) {r : Scalar Ω} {V : H Ω}
    (hg : DirichletGraph r V) :
    LiftGraph (r + b • j.scalar.value) (V + b • liftGradient j)
      (fun y => b * j.scalar.ζ y) := by
  refine ⟨contDiff_const.mul j.scalar.smooth,r,V,hg,?_,?_⟩
  · filter_upwards [Lp.coeFn_add r (b • j.scalar.value),Lp.coeFn_smul b j.scalar.value,
      j.scalar.value_ae] with y h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,smul_eq_mul]
  have hb (y : Plane) : Spatial.gradient (fun z => b * j.scalar.ζ z) y =
      b • Spatial.gradient j.scalar.ζ y := by
    change gradMap (fderiv ℝ (fun z => b * j.scalar.ζ z) y) =
      b • gradMap (fderiv ℝ j.scalar.ζ y)
    rw [fderiv_const_mul (j.scalar.smooth.differentiable (by simp) y) b,map_smul]
  filter_upwards [Lp.coeFn_add V (b • liftGradient j),Lp.coeFn_smul b (liftGradient j),
    gradTest_ae Ω _ j.scalar.smooth j.scalar.compact] with y h₁ h₂ h₃
  change liftGradient j y = _ at h₃
  rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,hb]

theorem segment_balance (a : ScalarSegment j ν s T F x α β) (ha : a.graphBound)
    (hs : s < T) (hα : Continuous α) (hβ : Continuous β)
    (hf : MemLp F 2 (volume.restrict (Icc s T))) :
    ∃ V P : ℝ → H Ω, MemLp V 2 (volume.restrict (Icc s T)) ∧
      (∀ᵐ t ∂volume.restrict (Icc s T),
        DirichletGraph (a.z t) (V t - β t • liftGradient j)) ∧
      (∀ᵐ t ∂volume.restrict (Icc s T), ∀ᵐ y ∂volume.restrict Ω,
        P t y = totalCurl a t y • (j.motion α β a.z t).val 0 y) ∧
      MemLp (fun t => P t - ν • V t + turnField Ω (F t)) 2 (volume.restrict (Icc s T)) ∧
      IntervalFlux s T (totalCurl a) (fun t => P t - ν • V t + turnField Ω (F t)) := by
  obtain ⟨V,hV,hg⟩ := ha
  let A (t : ℝ) := V t + β t • liftGradient j
  have hc : ContinuousOn (totalCurl a) (Icc s T) :=
    a.continuous.add (hβ.smul continuous_const).continuousOn
  have hA : MemLp A 2 (volume.restrict (Icc s T)) := hV.add
    ((hβ.smul continuous_const).continuousOn.memLp_of_subset_isCompact isCompact_Icc
      measurableSet_Icc (Subset.refl _))
  have hj : ∀ᵐ t ∂volume.restrict (Icc s T),
      LiftGraph (totalCurl a t) (A t) (fun y => β t * j.scalar.ζ y) :=
    hg.mono fun _ ht => scalar_graph j _ ht
  obtain ⟨L,hL,he⟩ := j.motion_multiplier hα hβ hV hg
  have htr : MemLp (fun t => L t (totalCurl a t)) 2 (volume.restrict (Icc s T)) := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hcont : Continuous (fun p : (Scalar Ω →L[ℝ] H Ω) × Scalar Ω => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    refine hL.of_le_mul (c := B) (hcont.comp_aestronglyMeasurable
      (hL.aestronglyMeasurable.prodMk (hc.aestronglyMeasurable measurableSet_Icc))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ((L t).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hcurl (t : ℝ) : IsCurl (j.motion α β a.z t) (totalCurl a t) :=
    j.velocity.recover_curl w.mean.dom.curl_bijective _ _ _
  have hi := (htr.sub (hA.const_smul ν)).add ((turnField Ω).comp_memLp' hf)
  refine ⟨A,fun t => L t (totalCurl a t),hA,?_,he.mono (fun _ ht => ht _),hi,
    a.curl_increment hs hc hcurl hj ?_ hi⟩
  · filter_upwards [hg] with t ht
    simpa only [A,add_sub_cancel_right] using ht
  filter_upwards [he] with t ht
  exact curl_stress w.mean.dom _ (j.velocity.recover_normal w.mean.dom.curl_bijective _ _ _)
    (hcurl t) _ (ht (totalCurl a t))
end SingleControl.Cone.Rough
