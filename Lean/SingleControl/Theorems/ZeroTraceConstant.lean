module
public import SingleControl.Theorems.ZeroTraceCutoff
public import SingleControl.ConeSubinterval
import Mathlib.Tactic.Positivity

/-! # The constant-input solution stays at rest

Continuity in the actual dual wall norm extends the terminal obstruction
from smooth interior cutoffs to the constant signal. Restrict the solution
to each shorter horizon before applying that obstruction.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.ZeroTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ α : ℝ → ℝ} {T M : ℝ}
    {l : VelocityInterpolation Ω M} {g : Signals c T}
    {w : V Ω T} {U : ℝ → H Ω}

open SingleControl.ClearanceBridge.Vary.Common

theorem rest_drift (Ω : Set Plane) (T : ℝ) : Velocity T 0 (fun _ => (0 : H Ω)) := by
  refine ⟨aestronglyMeasurable_const,Eventually.of_forall fun _ => ?_⟩
  filter_upwards [Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx
  rw [hx,Pi.zero_apply,norm_zero]

theorem compact_solution (hY : ProfileLift p Y) (ha : Available dom c Y 0 φ)
    (hT : 0 < T) (hα : Control T T α) (hg : JointTrace c φ α g)
    (l : VelocityInterpolation Ω M) :
    ∃ v W, Solution l 1 0 (fun _ => 0) 0 (wallSignal dom c T g) v W ∧ W T = 0 := by
  obtain ⟨v,W,hv⟩ := solve dom one_pos hT l (Solenoidal Ω).zero_mem (rest_drift Ω T)
    le_rfl 0 (wallSignal_trace dom g)
  refine ⟨v,W,hv,smooth_endpoint (l := l) (w := v) hY ha hT hα hg ?_⟩
  simp only [zero_smul]
  exact hv

theorem terminal_bound (dom : Domain Ω Γ) (hT : 0 < T)
    (hu : Solution l 1 0 (fun _ => 0) 0 (wallSignal dom c T g) w U) :
    ∃ C > 0, ∀ (g' : Signals c T) (v : V Ω T) (W : ℝ → H Ω),
      Solution l 1 0 (fun _ => 0) 0 (wallSignal dom c T g') v W → W T = 0 →
        ‖U T‖ ≤ C * wall_difference dom c T g' g := by
  refine (trace_continuity dom one_pos hT.le l 0 0
    ‖wallSignal dom c T g‖ le_rfl 0).elim ?_
  intro C hc
  refine ⟨C,hc.1,?_⟩
  intro g' v W hv hz
  have h := hc.2 _ (rest_drift Ω T) (wallSignal dom c T g') (wallSignal dom c T g)
    le_rfl v w W U hv hu T ⟨hT.le,le_rfl⟩
  have hh : ‖W T-U T‖ = ‖U T‖ := by rw [hz,zero_sub,norm_neg]
  exact hh.symm.trans_le ((le_add_of_nonneg_right (norm_nonneg (v-w))).trans h)

theorem constant_endpoint (hY : ProfileLift p Y) (ha : Available dom c Y 0 φ)
    (hφ : Inlet.Trace c φ) (hT : 0 < T) (hg : JointTrace c φ (fun _ => 1) g)
    (hu : Solution l 1 0 (fun _ => 0) 0 (wallSignal dom c T g) w U) :
    U T = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨C,hC,hb⟩ := terminal_bound dom hT hu
  obtain ⟨N,hN,hw⟩ := wall_modulus dom hφ T
  obtain ⟨ε,hε,he⟩ := exists_between (show 0 < ‖U T‖/(C*N) by positivity)
  obtain ⟨α,hα,he'⟩ := smooth_cutoff hT hε
  obtain ⟨g',hg'⟩ := joint_trace hφ hα.smooth.continuous T
  obtain ⟨v,W,hv,hz⟩ := compact_solution hY ha hT hα hg' l
  apply lt_irrefl ‖U T‖
  refine (hb g' v W hv hz).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left (hw _ _ _ _ hg' hg ε hε he') hC.le).trans_lt ?_
  rw [← mul_assoc,mul_comm]
  exact (lt_div_iff₀ (mul_pos hC hN)).mp he

theorem shift_constant (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ)
    (hg : JointTrace c φ (fun _ => 1) g) {t : ℝ} (hle : 0+t ≤ T)
    {g' : Signals c t} (hg' : JointTrace c φ (fun _ => 1) g') :
    ⇑(wallSignal dom c t g') =ᵐ[time t] fun r => wallSignal dom c T g (0+r) := by
  filter_upwards [wall_trace_values dom hg' hφ,shift_ae le_rfl hle
    (wall_trace_values dom hg hφ)] with x hx he
  exact hx.trans he.symm

theorem shift_body (Ω : Set Plane) {t : ℝ} (hle : 0+t ≤ T) :
    ⇑(0 : Drive Ω t) =ᵐ[time t] fun r => (0 : Drive Ω T) (0+r) := by
  filter_upwards [Lp.coeFn_zero (H Ω) 2 (time t),
    shift_ae le_rfl hle (Lp.coeFn_zero (H Ω) 2 (time T))] with x hx he
  exact hx.trans he.symm

theorem restrict_constant (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ)
    (hg : JointTrace c φ (fun _ => 1) g)
    (hu : Solution l 1 0 (fun _ => 0) 0 (wallSignal dom c T g) w U)
    {t : ℝ} (ht : t ≤ T) {g' : Signals c t} (hg' : JointTrace c φ (fun _ => 1) g') :
    ∃ v, Solution l 1 0 (fun _ => 0) 0 (wallSignal dom c t g') v U := by
  have hle : 0+t ≤ T := (zero_add t).trans_le ht
  refine (hu.shift (f' := 0) (g' := wallSignal dom c t g')
    dom.isOpen le_rfl hle (rest_drift Ω t) (EventuallyEq.refl _ _)
    (shift_body Ω hle) (shift_constant dom hφ hg hle hg')).elim ?_
  intro v hv
  obtain ⟨_,_,_,_,hp⟩ := hu.2
  have hi : U 0 = 0 := hp.initial
  have he : (fun t => U (0+t)) = U := funext fun r => congrArg U (zero_add r)
  refine ⟨v,?_⟩
  exact Eq.mp (congrArg₂ (fun x V => Solution l 1 x (fun _ => 0) 0 (wallSignal dom c t g') v V) hi he) hv.2

theorem stays_at_rest (hY : ProfileLift p Y) (ha : Available dom c Y 0 φ)
    (hφ : Inlet.Trace c φ) (hg : JointTrace c φ (fun _ => 1) g)
    (hu : Solution l 1 0 (fun _ => 0) 0 (wallSignal dom c T g) w U) :
    EqOn U 0 (Icc 0 T) ∧ w = 0 := by
  obtain ⟨_,_,_,_,hp⟩ := hu.2
  have he : EqOn U 0 (Icc 0 T) := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t
      exact hp.initial
    obtain ⟨g',hg'⟩ := joint_trace (α := fun _ => 1) hφ continuous_const t
    obtain ⟨v,hv⟩ := restrict_constant dom hφ hg hu ht.2 hg'
    exact constant_endpoint hY ha hφ h hg' hv
  refine ⟨he,Lp.ext ?_⟩
  filter_upwards [hp.agrees,ae_restrict_mem measurableSet_Icc,
    Lp.coeFn_zero (X Ω) 2 (time T)] with t ht hi ht'
  apply val_injective dom.isOpen
  rw [← ht,ht',Pi.zero_apply,map_zero]
  exact he hi

end SingleControl.Theorems.ZeroTrace
