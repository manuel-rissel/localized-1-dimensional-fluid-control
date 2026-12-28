module
public import SingleControl.CalibrationSignedSample
public import SingleControl.ConeDrift
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Transport on the active interval -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 2200000

open SingleControl.Pulse.Cartesian.Flux
variable {A : Set Plane}

theorem window_exists (T a b μ : ℝ) (M N : Scalar (interior A) →L[ℝ] H (interior A)) :
    ∃ E : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T, Transported E (window a b μ M N) := by
  let r := (Ioc a b).indicator (fun _ => (-1:ℝ))
  have hr : AEStronglyMeasurable r (time T) :=
    aestronglyMeasurable_const.indicator measurableSet_Ioc
  have hb : ∀ᵐ t ∂time T, |r t| ≤ 1 := by
    refine Eventually.of_forall fun t => ?_
    by_cases h : t ∈ Ioc a b <;> simp [r,h]
  refine (Cone.Rough.drift hr hb ((turnField (interior A)).comp (M + μ • N))).elim ?_
  intro E hE
  refine ⟨E,fun w => ?_⟩
  filter_upwards [hE.2 w] with t ht
  intro z
  rw [ht z,window,ContinuousLinearMap.comp_apply]
  by_cases h : t ∈ Ioc a b <;> simp [r,h]

variable {T : ℝ}

section
variable {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {a b μ : ℝ} {M N : Scalar (interior A) →L[ℝ] H (interior A)}

theorem window_bound (he : Transported B (window a b μ M N)) :
    Bounded B (‖curl (interior A)‖ * ‖M + μ • N‖) := by
  intro w
  filter_upwards [he w] with t ht
  intro z
  rw [ht z,abs_neg,← gradient_pair,window]
  by_cases h : t ∈ Ioc a b
  · rw [indicator_of_mem h]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [testGradient_norm,mul_comm ‖curl (interior A)‖,mul_assoc ‖M + μ • N‖]
    exact mul_le_mul_of_nonneg_right (((M + μ • N).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((curl (interior A)).le_opNorm _) (norm_nonneg _))) (norm_nonneg _)
  rw [indicator_of_notMem h]
  simp
  positivity

end

private theorem sum_eval (F G : Load (interior A) T) :
    ∀ᵐ t ∂time T, ∀ z, (F+G) t z = F t z + G t z := by
  filter_upwards [Lp.coeFn_add F G] with t ht
  intro z
  exact congrArg (fun f : X (interior A) →L[ℝ] ℝ => f z) ht

private theorem diff_apply {x y a b c d e r : ℝ} (h : |y| ≤ a*b*c*d) (h₁ : e = x+y)
    (hr : r = b) (hb : 0 ≤ b) : |e-x| ≤ a*‖r‖*c*d := by
  rw [h₁,add_sub_cancel_left,hr,Real.norm_eq_abs,abs_of_nonneg hb]
  exact h

theorem drift_gap {E : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T} {r : ℝ}
    (he : Bounded E (‖curl (interior A)‖ * r)) (hr : 0 ≤ r) (B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T) :
    DriftDistance (B + E) B (Lp.const 2 (time T) r) := by
  intro w
  filter_upwards [he w,sum_eval (B w) (E w),Lp.coeFn_const 2 (time T) r] with t ht hm hn
  exact fun z => diff_apply (ht z) (hm z) hn hr

private theorem add_apply_bound {x y a b c d e : ℝ} (h : |x| ≤ a*c*d)
    (k : |y| ≤ b*c*d) (h₁ : e = x+y) : |e| ≤ (a+b)*c*d := by
  rw [h₁,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h k)

variable {C : ℝ} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

theorem drift_add {E : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T} {r : ℝ}
    (he : Bounded E r) (hb : Bounded B C) :
    Bounded (B+E) (C + r) := by
  intro w
  filter_upwards [he w,hb w,sum_eval (B w) (E w)] with t ht hc hm
  exact fun z => add_apply_bound (hc z) (ht z) (hm z)

end SingleControl.Calibration
