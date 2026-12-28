module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Smooth time masks with disjoint closed supports -/
@[expose] public noncomputable section
namespace SingleControl.Joint
open Filter Set MeasureTheory Function
open scoped Topology ContDiff

structure Mask where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  nonneg : ∀ x, 0 ≤ f x
  periodic : Periodic f 1
  mass : (∫ x in (0:ℝ)..1, f x) = 1

def Mask.fast (b : Mask) (n : ℕ) (x : ℝ) := b.f (((n:ℝ)+1)*x)

theorem period_bound {f : ℝ → ℝ} (hf : Continuous f) (hp : Periodic f 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x => ?_⟩
  have hx : x - ⌊x⌋ * (1:ℝ) ∈ Icc (0:ℝ) 1 := by
    rw [mul_one]
    exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have he := hC _ hx
  rw [hp.sub_int_mul_eq,Real.norm_eq_abs] at he
  exact he.trans (le_max_left _ _)

private theorem normalize {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f) (hp : Periodic f 1)
    (hn : ∀ x, 0 ≤ f x) (hx : ∃ x ∈ Icc (0:ℝ) 1, 0 < f x) :
    ∃ b : Mask, ∀ x, f x = 0 → b.f x = 0 := by
  let m := ∫ x in (0:ℝ)..1, f x
  have hm : 0 < m := intervalIntegral.integral_pos zero_lt_one hs.continuous.continuousOn
    (fun x _ => hn x) hx
  refine ⟨⟨fun x => f x / m,hs.div_const _,fun x => div_nonneg (hn x) hm.le,
    fun x => congrArg (· / m) (hp x),?_⟩,fun x he => ?_⟩
  · rw [intervalIntegral.integral_div,div_self hm.ne']
  · change f x / m = 0
    rw [he,zero_div]

theorem pair_masks : ∃ b d : Mask, ∀ n : ℕ,
    Disjoint (tsupport (b.fast n)) (tsupport (d.fast n)) := by
  let u (x : ℝ) := Real.cos (2*Real.pi*x)
  have hu : ContDiff ℝ ∞ u := (contDiff_const.mul contDiff_id).cos
  have hp : Periodic u 1 := by
    intro x
    unfold u
    rw [mul_add,mul_one,Real.cos_add_two_pi]
  let B : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have ho : B 1 = 1 := B.eventuallyEq_one.eq_of_nhds
  obtain ⟨b,hb⟩ := normalize (B.contDiff.comp hu) (fun x => congrArg B (hp x))
    (fun x => B.nonneg) ⟨0,by simp,by simp [u,ho]⟩
  have ha : u (1/2) = -1 := by
    unfold u
    rw [show 2*Real.pi*(1/2) = Real.pi by ring,Real.cos_pi]
  obtain ⟨d,hd⟩ := normalize (B.contDiff.comp hu.neg) (fun x => congrArg B (congrArg Neg.neg (hp x)))
    (fun x => B.nonneg) ⟨1/2,by norm_num,by simp only [Function.comp_apply,ha,neg_neg,ho,zero_lt_one]⟩
  have hpos {x : ℝ} (hx : B x ≠ 0) : 1/2 ≤ x := by
    have h : x ∈ Function.support B := hx
    rw [B.support_eq,Metric.mem_ball,Real.dist_eq] at h
    change |x-1| < 1/2 at h
    linarith [(abs_lt.mp h).1]
  refine ⟨b,d,fun n => ?_⟩
  let v (x : ℝ) := u (((n:ℝ)+1)*x)
  have hv : Continuous v := hu.continuous.comp (continuous_const.mul continuous_id)
  have hi : tsupport (b.fast n) ⊆ {x | 1/2 ≤ v x} :=
    closure_minimal (fun x hx => hpos fun he => hx (hb _ he)) (isClosed_le continuous_const hv)
  have hj : tsupport (d.fast n) ⊆ {x | 1/2 ≤ -v x} :=
    closure_minimal (fun x hx => hpos fun he => hx (hd _ he)) (isClosed_le continuous_const hv.neg)
  exact disjoint_left.mpr fun x hx hy => by
    have hs : 1/2 ≤ v x := hi hx
    have ht : 1/2 ≤ -v x := hj hy
    linarith

end SingleControl.Joint
