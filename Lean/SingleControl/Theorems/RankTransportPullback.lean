module

public import SingleControl.Theorems.RankTransportPeriodicCover
public import FlowAnalysis.FlowSobolevGenerator

/-! # The periodic moving frame for the linearised support argument -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter FlowAnalysis ControlFoundations
open TorusFourier PhysicalPhaseSpace
open RealSmoothSobolev hiding smoothImage
open AdjointScalar (scalars encode curl velocity velocity_div)
open DistributionScalarGroup (U U_zero U_add U_inv U_bound U_velocity scalar_generator)
open DistributionCancel (transport transport_lie)
open Counting (periodicL2 smoothImage periodicVorticities periodic_smooth)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder

variable {Y : SmoothField} {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}
  {ω : Set Torus} {q : ℝ → scalars} {t : ℝ}

open AdjointPush (push field push_tsupport)
open FlowSobolevGroup (pullback smoothPullback pullback_ofSmooth)
open FlowSobolevGenerator (smoothGenerator)

theorem field_div (hY : Y ∈ solenoidalFields) :
    ∀ x, PhysicalStress.divergence (field Y).value x = 0 := hY

/-- Ordinary composition with the signed area-preserving particle flow. -/
def advect (hY : Y ∈ solenoidalFields) (r : ℝ) : scalars →ₗ[ℝ] scalars :=
  AdjointScalar.first.comp ((smoothPullback (field Y) (field_div hY) r).comp encode)

theorem advect_zero (hY : Y ∈ solenoidalFields) (p : scalars) : advect hY 0 p = p := by
  rw [advect,LinearMap.comp_apply,LinearMap.comp_apply,FlowSobolevGroup.smoothPullback_zero]
  rfl

theorem advect_curl (hY : Y ∈ solenoidalFields) (F : SmoothField) (r : ℝ) :
    advect hY r (curl F) = curl (push Y (-r) F) := by
  apply Subtype.ext
  funext x
  rw [passive_formula hY,neg_neg]
  rfl

theorem advect_encode (hY : Y ∈ solenoidalFields) (p : scalars) (r : ℝ) :
    smoothPullback (field Y) (field_div hY) r (encode p) = encode (advect hY r p) := rfl

theorem transport_encode (hY : Y ∈ solenoidalFields) (p : scalars) :
    smoothGenerator (field Y) (encode p) = encode (transport Y p) := by
  apply Subtype.ext
  funext x
  have h := (p.property.1.differentiable (by simp) x).hasFDerivAt.prodMk
    (hasFDerivAt_const (0:ℝ) x)
  change fderiv ℝ (fun y => (p.val y,(0:ℝ))) x (Y.val x) = ((transport Y p).val x,0)
  rw [h.fderiv,DistributionCancel.transport_apply Y p hY]
  rfl

private theorem joint {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : ℝ → X →L[ℝ] X) (hP : ∀ x, Continuous fun t => P t x)
    (hB : ∀ t, ∃ C : ℝ, ∀ s ∈ Metric.closedBall t 1, ‖P s‖ ≤ C) :
    Continuous (fun z : ℝ × X => P z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨C,hb⟩ := hB z.1
  have h : Tendsto (fun p : ℝ × X => P p.1 (p.2-z.2)) (𝓝 z) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun p : ℝ × X => C * ‖p.2-z.2‖) ?_ ?_
    · have ht : ContinuousAt Prod.fst z := continuousAt_fst
      filter_upwards [ht.preimage_mem_nhds (Metric.closedBall_mem_nhds z.1 zero_lt_one)] with p hp
      exact ((P p.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb _ hp) (norm_nonneg _))
    simpa only [sub_self,norm_zero,mul_zero] using
      (((continuous_snd.tendsto z).sub_const z.2).norm.const_mul C)
  have ht := ((hP z.2).comp continuous_fst).tendsto z
  simpa only [ContinuousAt,Function.comp_def,map_sub,sub_add_cancel,zero_add] using h.add ht

theorem pullback_joint (hY : Y ∈ solenoidalFields) :
    Continuous (fun z : ℝ × Space 0 => pullback (field Y) (field_div hY) 0 z.1 z.2) := by
  apply joint _ (FlowSobolevGroup.continuous_pullback _ _ 0)
  intro r
  obtain ⟨C,_,hb⟩ := FlowSobolevGroup.exists_compact_opNorm_bound (field Y) (field_div hY) 0
    (Metric.closedBall r 1) (isCompact_closedBall _ _)
  exact ⟨C,hb⟩

end SingleControl.Theorems.RankTransport
