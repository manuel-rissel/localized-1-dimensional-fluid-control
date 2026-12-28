module
public import SingleControl.CalibrationTraceEstimate
public import SingleControl.ConeFrameFunctional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A bounded tangential velocity trace on the entire wall -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000
variable {L δ s d : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {u : Plane → Vec} {ξ : Plane → ℝ} {j : H1 Ω}

abbrev Wall (L : ℝ) := Lp ℝ 2 (volume.restrict (Ico (0:ℝ) L))

def tangential (f : Frame L) (u : Plane → Vec) (s : ℝ) :=
  ⟪u (f.point s), turn (vector (f.n s))⟫_ℝ

theorem tangent_le (f : Frame L) (u : Plane → Vec) (s : ℝ) :
    ‖tangential f u s‖ ≤ ‖u (f.point s)‖ := by
  have hv : ‖vector (f.n s)‖ ^ 2 = (1:ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply]
    simpa [Fin.sum_univ_two,vector,pow_two] using f.unit s
  have h₀ : ‖turn (vector (f.n s))‖ = 1 := by
    rw [Arc.turn_norm]
    nlinarith only [hv,norm_nonneg (vector (f.n s))]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [h₀,mul_one])

theorem tangent_cont (f : Frame L) (hu : Continuous u) : Continuous (tangential f u) := by
  have hh : Continuous (fun s => vector (f.n s)) := by unfold vector; fun_prop
  exact (hu.comp f.cp).inner (turn.continuous.comp hh)

theorem tangent_mem (f : Frame L) (hu : Continuous u) :
    MemLp (tangential f u) 2 (volume.restrict (Ico (0:ℝ) L)) := by
  have h := tangent_cont f hu
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn
    h.continuousOn
  refine MemLp.of_bound h.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with s hs
  exact hC _ (Ico_subset_Icc_self hs)

def graph (f : Frame L) (Ω : Set Plane) : Submodule ℝ (H1 Ω × Wall L) where
  carrier := {p | ∃ u : Plane → Vec, ContDiff ℝ ∞ u ∧
    ⇑(p.1.val 0) =ᵐ[volume.restrict Ω] u ∧ ⇑p.2 =ᵐ[volume.restrict (Ico (0:ℝ) L)] tangential f u}
  zero_mem' := by
    refine ⟨0,contDiff_const,Lp.coeFn_zero _ _ _,?_⟩
    exact (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun _ => (inner_zero_left _).symm)
  add_mem' := by
    rintro ⟨j,a⟩ ⟨k,b⟩ ⟨u,hu,he,ha⟩ ⟨v,hv,hf,hb⟩
    refine ⟨u+v,hu.add hv,(Lp.coeFn_add (j.val 0) (k.val 0)).trans (he.add hf),?_⟩
    filter_upwards [Lp.coeFn_add a b,ha,hb] with y hy h₁ h₂
    exact hy.trans (by simp only [Pi.add_apply,h₁,h₂,tangential,inner_add_left])
  smul_mem' := by
    rintro r ⟨j,a⟩ ⟨u,hu,he,ha⟩
    refine ⟨r • u,hu.const_smul r,(Lp.coeFn_smul r (j.val 0)).trans ?_,?_⟩
    · exact he.mono fun _ hx => congrArg (r • ·) hx
    filter_upwards [Lp.coeFn_smul r a,ha] with y hy h₁
    exact hy.trans (by simp only [Pi.smul_apply,h₁,tangential,real_inner_smul_left,smul_eq_mul])


theorem graph_le (tube : Tube f A E δ) (h : Domain (interior A) Γ) :
    ∃ C : ℝ, ∀ j a, (j,a) ∈ graph f (interior A) → ‖a‖ ≤ C * ‖j‖ := by
  refine ⟨√(6/δ),?_⟩
  rintro j a ⟨u,hu,he,ha⟩
  have hi : IntegrableOn (fun s => ‖u (f.point s)‖^2) (Ico (0:ℝ) L) :=
    ((hu.continuous.comp f.cp).norm.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hδ := tube.depth
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Lp.norm_sq_eq_integral_norm_sq]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi ?_).trans
    (trace_estimate tube h hu he)
  filter_upwards [ha] with y hy
  simp only [hy]
  exact pow_le_pow_left₀ (norm_nonneg _) (tangent_le f u y) _

theorem trace_exists (tube : Tube f A E δ) (h : Domain (interior A) Γ) :
    ∃ B : H1 (interior A) →L[ℝ] Wall L,
      ∀ (j : H1 (interior A)) (u : Plane → Vec), ContDiff ℝ ∞ u →
        ⇑(j.val 0) =ᵐ[volume.restrict (interior A)] u →
          ⇑(B j) =ᵐ[volume.restrict (Ico (0:ℝ) L)] tangential f u := by
  refine (extend_graph (graph f (interior A)) (graph_le tube h)).elim ?_
  intro B hB
  refine ⟨B,?_⟩
  intro j u hu he
  have hm := tangent_mem f hu.continuous
  rw [hB j (hm.toLp _) ⟨u,hu,he,hm.coeFn_toLp⟩]
  exact hm.coeFn_toLp

theorem tangential_normal (f : Frame L) (ξ : Plane → ℝ) :
    tangential f (turn ∘ gradient ξ) = f.normal ξ := by
  funext s
  unfold Frame.normal
  rw [← Planar.WallData.gradient_pair]
  simp [tangential,PiLp.inner_apply,Fin.sum_univ_two,add_comm,mul_comm]

end SingleControl.Calibration
