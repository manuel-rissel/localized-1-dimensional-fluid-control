module
public import SingleControl.CalibrationGraph
public import SingleControl.ConeFrameFunctional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The load of an arbitrary square-integrable full-wall error -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000
variable {L δ s d : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {u : Plane → Vec} {ξ : Plane → ℝ} {j : H1 Ω}

private theorem test_recovery (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    {ξ : Plane → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hw : ∀ x ∈ frontier A, ξ x = 0) :
    ⇑(recover h (tube.laplaceTest (hξ.of_le (by simp)))) =ᵐ[volume.restrict (interior A)]
      turn ∘ gradient ξ := by
  have h₂ : ContDiff ℝ 2 ξ := hξ.of_le (by simp)
  obtain ⟨G,hG,hv⟩ := potential_weak h (tube.laplaceTest h₂)
  have hu : ⇑(potentialMap h (tube.laplaceTest h₂)) =ᵐ[volume.restrict (interior A)] ξ := by
    rw [tube.inverse_test h h₂ hw]
    exact scalar_ae tube.compact h₂.continuous.continuousOn
  have hg := (hG.classical h.isOpen h.bounded hξ hu (laplace_continuous h₂)
    (scalar_ae tube.compact (laplace_continuous h₂).continuousOn)).1
  rw [hv]
  filter_upwards [turnField_ae G,hg] with x hx he using hx.trans (congrArg turn he)

def readNormal (tube : Tube f A E δ) (h : Domain (interior A) Γ) :
    Scalar (interior A) →L[ℝ] Wall L :=
  (trace_exists tube h).choose.comp ((tangent (interior A)).comp
    (reconstruction h.curl_bijective).toContinuousLinearMap)

theorem readNormal_test (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (hξ : ContDiff ℝ ∞ ξ) (hw : ∀ x ∈ frontier A, ξ x = 0) :
    ⇑(readNormal tube h (tube.laplaceTest (hξ.of_le (by simp)))) =ᵐ[volume.restrict (Ico (0:ℝ) L)]
      f.normal ξ := by
  rw [← tangential_normal]
  exact (trace_exists tube h).choose_spec _ _ (turn.contDiff.comp (smooth_gradient hξ))
    (test_recovery tube h hξ hw)

def wallLoad (tube : Tube f A E δ) (h : Domain (interior A) Γ) :
    Wall L →L[ℝ] Scalar (interior A) →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (Scalar (interior A)) (Wall L) ℝ).flip (readNormal tube h)
    |>.comp (innerSL ℝ)

theorem wallLoad_test (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (a : Wall L) (hξ : ContDiff ℝ ∞ ξ) (hw : ∀ x ∈ frontier A, ξ x = 0) :
    wallLoad tube h a (tube.laplaceTest (hξ.of_le (by simp))) =
      ∫ s in Ico (0:ℝ) L, f.normal ξ s * a s := by
  change ⟪a, readNormal tube h _⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [readNormal_test tube h hξ hw] with s hs
  rw [hs]
  rfl

private theorem translate_period {u : ℝ → ℝ} (hp : Function.Periodic u L)
    (hL : 0 < L) (θ : ℝ) :
    (∫ s in Ico 0 L, u s) = ∫ y in Ico 0 L, u (θ+y) := by
  have he := hp.intervalIntegral_add_eq 0 θ
  rw [zero_add] at he
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL.le,← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_comp_add_left,add_zero,he]

variable {c : Arcs (interior A) Γ} {θ : ℝ} {ψ : ℝ → ℝ}

theorem physical_trace (align : AlignedFrame f c θ) (tube : Tube f A E δ)
    (h : Domain (interior A) Γ) (hψ : ∀ y ∉ Ioo 0 c.L, ψ y = 0)
    {a : Cone.Rough.BoundaryData c} (ha : ⇑a =ᵐ[Cone.Inlet.ds c] ψ)
    (hξ : ContDiff ℝ ∞ ξ) (hw : ∀ x ∈ frontier A, ξ x = 0) :
    (∫ s in Ico (0:ℝ) L, f.normal ξ s * fullTrace f θ ψ s) =
      functional h a (tube.laplaceTest (hξ.of_le (by simp))) := by
  rw [functional_test tube h a hξ hw]
  let v := fun y => ψ y * normalDerivative c ξ y
  have hoff (y : ℝ) (hy : y ∉ Ioo 0 c.L) : v y = 0 := by simp [v,hψ y hy]
  let u := fun s => f.normal ξ s * fullTrace f θ ψ s
  have hp : Function.Periodic u L := by
    intro s
    simp only [u,fullTrace_periodic f θ ψ s,Frame.normal,f.period s,f.periodN s]
  refine (translate_period hp f.length θ).trans ?_
  have he : EqOn (fun y => u (θ+y)) v (Ico 0 L) := by
    intro y hy
    simp only [u,fullTrace_shift f θ ψ hy,v]
    by_cases hi : y ∈ Ioo 0 c.L
    · rw [align.normal ξ (Ioo_subset_Icc_self hi),mul_comm]
    rw [hψ _ hi,mul_zero,zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ico he,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ico 0 L) (f := v) (fun y hy =>
      hoff y (fun hi => hy ⟨hi.1.le,hi.2.trans align.1⟩)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := region c) (f := v)
      (fun y hy => hoff y (fun hi => hy (Or.inl hi)))]
  apply integral_congr_ae
  filter_upwards [ha] with y hy
  rw [hy]

end SingleControl.Calibration
