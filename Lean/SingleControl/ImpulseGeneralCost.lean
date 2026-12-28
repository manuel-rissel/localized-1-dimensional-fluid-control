module
public import SingleControl.ImpulseGeneralSegment
public import SingleControl.MeshPulseCost
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Budget for the time derivative of the wall lift in L¹ -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.Calibration (signedDrift)
open SingleControl.Mesh.Energy (signedAdvection signed_transport cut_sub window_products)
open Planar.FreeControl (sourceMap source_graph lift_derivative continuous_mem)
open SingleControl.AppendixWall (baseCost cost cost_nonneg)
variable {Ω A Γ : Set Plane} {s : Slot} {g T B C R : ℝ} {dom : Domain (interior A) Γ}
  {V : H (interior A)} {a b : ℝ → ℝ} {W Q Z : ℝ → Scalar (interior A)}
  {P G L F : ℝ → H (interior A)} {u : Flow}
variable {r : Background (interior A) T B a F} {old : Scalar (interior A)}

theorem transport {W Z z y : Scalar Ω} {D P G V J H₀ : H Ω}
    {a b : ℝ} {dom : Domain Ω Γ}
    (h : Wind V) (hl : SmoothLift z D B)
    (hg : DirichletGraph (Z-z) (G-D)) (ha : |a| ≤ B) (hz : ‖z‖ ≤ B)
    (hw : ‖recover dom (W-Z)‖^2 ≤ C) (hr : B * ‖recover dom‖ ≤ R)
    (ht : Transports Z (air dom W V (a+b)) (P-J)) :
    TransportLaw (Z-z) (G-D) (P-G+H₀-sourceMap dom y) (H₀-D) J
      (cost dom V B C b + ‖y‖) R := by
  obtain ⟨X,Y,hx,hy,he⟩ := AppendixWall.transport h hl hg ha hz hw hr ht H₀ 0
  simp only [sub_zero] at he
  refine ⟨X,Y-sourceMap dom y,hx,?_,by rw [he]; abel⟩
  rw [inner_sub_right,source_graph dom hg]
  exact (abs_sub _ _).trans ((add_le_add hy (abs_real_inner_le_norm _ _)).trans_eq (by ring))

def body (F D : ℝ → H Ω) (t : ℝ) := turnField Ω (F t) - D t

def quota (dom : Domain Ω Γ) (V : H Ω) (B C T : ℝ) :=
  max 0 (max (B * ‖recover dom‖) (max B (max (2*B+2*B^2*T)
    (baseCost dom V B C*T + B*‖V‖*1 + B))))

theorem Background.body_mem (r : Background (interior A) T B a F) :
    MemLp (body F r.D) 2 (time T) :=
  ((turnField _).comp_memLp' r.force).sub (continuous_mem r.gradient)

theorem Background.body_budget (r : Background (interior A) T B a F)
    (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (hg : 0 ≤ g) :
    (∫ v in Icc 0 (span s g), ‖body F r.D (shift s g v)‖^2) ≤ 2*B+2*B^2*T := by
  have hT : 0 ≤ T := by unfold origin at hz; linarith [sq_nonneg s.r]
  have h₁ : IntegrableOn (fun t => ‖body F r.D t‖^2) (Icc 0 T) :=
    r.body_mem.integrable_norm_pow (by norm_num)
  have h₂ : IntegrableOn (fun t => 2*‖F t‖^2) (Icc 0 T) :=
    (r.force.integrable_norm_pow (by norm_num)).const_mul _
  have h₃ : IntegrableOn (fun _ => 2*B^2) (Icc (0:ℝ) T) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (short_integral (f := fun t => ‖body F r.D t‖^2)
    hz ht hg h₁ (fun _ => sq_nonneg _)).trans ?_
  refine (setIntegral_mono_ae_restrict h₁ (h₂.add h₃) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    have hb := norm_sub_le (turnField (interior A) (F t)) (r.D t)
    rw [turnField_norm] at hb
    refine (pow_le_pow_left₀ (norm_nonneg _) (hb.trans (add_le_add le_rfl (r.normal t h))) 2).trans ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖F t‖-B)]
  · simp only [Pi.add_apply]
    rw [integral_add h₂ h₃,integral_const_mul,setIntegral_const,Real.volume_real_Icc,sub_zero,
      max_eq_left hT,smul_eq_mul,mul_comm T]
    exact add_le_add (mul_le_mul_of_nonneg_left r.energy (by norm_num)) le_rfl

theorem Background.toll (r : Background (interior A) T B a F)
    (dom : Domain (interior A) Γ) (V : H (interior A)) (C : ℝ)
    (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (hg : 0 ≤ g)
    (hc : Continuous b) (hb : Function.support b ⊆ s.window)
    (hm : (∫ t in Flux.times s.stop s.r, ‖b t‖) ≤ 1)
    (hv : (∫ t in Icc (origin s g) s.stop, ‖r.d t‖) ≤ B) :
    let d := fun t => cost dom V B C (b (shift s g t)) + ‖r.d (shift s g t)‖
    IntegrableOn d (Icc 0 (span s g)) ∧
    (∫ t in Icc 0 (span s g), d t) ≤ baseCost dom V B C*T + B*‖V‖*1 + B := by
  have hB := r.positive
  have hi : Continuous (shift s g) := continuous_const.add continuous_id
  have h₁ : IntegrableOn (fun _ => baseCost dom V B C) (Icc 0 (span s g)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h₂ : IntegrableOn (fun t => B*‖V‖*‖b (shift s g t)‖) (Icc 0 (span s g)) :=
    ((hc.comp hi).norm.integrableOn_Icc).const_mul _
  have h₃ : IntegrableOn (fun t => ‖r.d (shift s g t)‖) (Icc 0 (span s g)) :=
    (shift_continuous hz ht r.speed).norm.integrableOn_compact isCompact_Icc
  have hh : span s g ≤ T := by unfold span; unfold origin at hz; linarith
  have hv' := (Slice.shifted (s := s) hg (fun t => ‖r.d t‖)).trans_le hv
  have hs : 0 ≤ span s g := add_nonneg hg (sq_nonneg _)
  have h₀ : 0 ≤ baseCost dom V B C := by unfold baseCost; positivity
  have h₁₂ : IntegrableOn (fun t => baseCost dom V B C + B*‖V‖*‖b (shift s g t)‖)
      (Icc 0 (span s g)) := h₁.add h₂
  refine ⟨h₁₂.add h₃,?_⟩
  unfold AppendixWall.cost
  rw [integral_add h₁₂ h₃,integral_add h₁ h₂,integral_const_mul,
    Mesh.Energy.pulse_budget hg hb,setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hs,
    smul_eq_mul,mul_comm (span s g)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh h₀)
    (mul_le_mul_of_nonneg_left hm (by positivity))) hv'

end SingleControl.ImpulseGeneral
