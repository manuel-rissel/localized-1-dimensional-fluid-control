module
public import SingleControl.CalibrationEffective
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Dependence of body and wall loads on the normal signal -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1500000


open Planar.ArcControl
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {T C M : ℝ} {Y : H Ω}
  {α α' : ℝ → ℝ} {r r' : Lp ℝ 2 (time T)}
  {B B' : Cone.Rough.V Ω T →L[ℝ] Load Ω T}

structure Channel (Y : H Ω) (α : ℝ → ℝ) (r : Lp ℝ 2 (time T))
    (B : Cone.Rough.V Ω T →L[ℝ] Load Ω T) (C : ℝ) : Prop where
  value : ⇑r =ᵐ[time T] α
  physical : ∃ J, Multiplies T (fun t => α t • Y) J ∧ Transported B J
  bound : Bounded B C

theorem profile_bound (hy : ProfileLift p Y) (dom : Domain Ω Γ) :
    ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ M := by
  obtain ⟨u,hu,he⟩ := hy.smooth
  obtain ⟨C,hC⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn hu.continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [he,ae_restrict_mem dom.isOpen.measurableSet] with x hx hx'
  rw [hx]
  exact (hC x (subset_closure hx')).trans (le_max_left _ _)

theorem channel_exists (dom : Domain Ω Γ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hy : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ M)
    (ha : Continuous α) (hr : ⇑r =ᵐ[time T] α) (hc : ∀ t ∈ Icc 0 T, ‖α t‖ ≤ C) :
    ∃ B, Channel Y α r B (C*M*‖curl Ω‖) := by
  have hv : Velocity T (C*M) (fun t => α t • Y) := by
    refine ⟨(ha.smul continuous_const).aestronglyMeasurable,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [hy,Lp.coeFn_smul (α t) Y] with x hx hx'
    rw [hx',Pi.smul_apply,norm_smul]
    exact mul_le_mul (hc t ht) hx (norm_nonneg _) hC
  obtain ⟨J,B,hm,ht,hb⟩ := hv.transport (mul_nonneg hC hM) dom.isOpen
  exact ⟨B,hr,⟨J,hm,ht⟩,hb⟩

theorem Channel.distance {C' : ℝ} (h : Channel Y α r B C) (h' : Channel Y α' r' B' C')
    (hy : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ M) :
    DriftDistance B B' (M • absolute (r-r')) := by
  obtain ⟨J,hm,ht⟩ := h.physical
  obtain ⟨J',hm',ht'⟩ := h'.physical
  apply ht.distance ht' hm hm'
  filter_upwards [Lp.coeFn_smul M (absolute (r-r')),absolute_eq (r-r'),Lp.coeFn_sub r r',
    h.value,h'.value] with t he ha hd hv hv'
  filter_upwards [Lp.coeFn_smul (α t) Y,Lp.coeFn_smul (α' t) Y,hy] with x hx hx' hy'
  rw [he,Pi.smul_apply,smul_eq_mul,ha,hd,Pi.sub_apply,hv,hv',hx,hx',Pi.smul_apply,
    Pi.smul_apply,← sub_smul,norm_smul,mul_comm M]
  exact mul_le_mul_of_nonneg_left hy' (norm_nonneg _)

variable {R : ℕ → Lp ℝ 2 (time T)}

theorem channel_zero (h : Tendsto R atTop (𝓝 r)) (M : ℝ) :
    Tendsto (fun n => M • absolute (R n-r)) atTop (𝓝 0) := by
  have hv := h.sub (tendsto_const_nhds (x := r))
  rw [sub_self] at hv
  simpa only [smul_zero] using (absolute_zero hv).const_smul M

theorem scaled_limit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X)
    (h : Tendsto R atTop (𝓝 r)) :
    Tendsto (fun n => scaled x (R n)) atTop (𝓝 (scaled x r)) :=
  (((ContinuousLinearMap.toSpanSingleton ℝ x).compLpL 2 (time T)).continuous.tendsto r).comp h

theorem force_limit (dom : Domain Ω Γ) {j : Reset.Drive Ω T} {F : ℕ → Reset.Drive Ω T}
    {g : Signals c T} {G : ℕ → Signals c T}
    (hj : Tendsto F atTop (𝓝 j)) (hg : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun n => Cone.Rough.wallLoad dom 1 (F n) (G n)) atTop
      (𝓝 (Cone.Rough.wallLoad dom 1 j g)) :=
  (((body Ω T).continuous.tendsto j).comp hj).add
    ((((wallMap Ω T 1).comp (wallSignal dom c T)).continuous.tendsto g).comp hg)

private theorem loading (F G : Load Ω T) :
    ∀ᵐ t ∂time T, ∀ z, (F+G) t z = F t z + G t z := by
  filter_upwards [Lp.coeFn_add F G] with t ht
  intro z
  exact congrArg (fun f : X Ω →L[ℝ] ℝ => f z) ht

private theorem real_shift {p q a b d K : ℝ} (h : |a-b| ≤ K) (hp : p = a+d) (hq : q = b+d) :
    |p-q| ≤ K := by rw [hp,hq,add_sub_add_right_eq_sub]; exact h

theorem gap_right (h : DriftDistance B B' r) (D : Cone.Rough.V Ω T →L[ℝ] Load Ω T) :
    DriftDistance (B+D) (B'+D) r := by
  intro w
  filter_upwards [h w,loading (B w) (D w),loading (B' w) (D w)] with t ht ha hb
  exact fun z => real_shift (ht z) (ha z) (hb z)

end SingleControl.Calibration
