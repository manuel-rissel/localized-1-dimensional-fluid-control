module
public import SingleControl.Theorems.CycleEqual

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit uniform L² cost for creating the silent seams -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace
open SingleControl.Reversal SingleControl.Pulse SingleControl.TransportBridge
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {a b d e t T κ δ σ w η ε L ν : ℝ} {A : Type} [TopologicalSpace A]
  {C D : A → ℝ → ℝ} {α β χ : ℝ → ℝ}


theorem Mask.trim_abs (h : Mask κ δ χ) (α : ℝ → ℝ) (t : ℝ) :
    |trim χ α t| ≤ |α t| := by
  rw [trim,abs_mul,abs_of_nonneg (sub_nonneg.mpr (h.range _).2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (h.range _).1)

variable {M : ℝ}

theorem Mask.pointwise (h : Mask κ δ χ) (hM : |deriv α t| ≤ M) :
    (trim χ α t - α t)^2 ≤
      χ (Pulse.primitive α t) * α t * α t +
        Pulse.primitive χ (Pulse.primitive α t) * deriv α t + δ*M := by
  have hr := h.range (Pulse.primitive α t)
  have hs := h.bound (Pulse.primitive α t)
  have hd := mul_le_mul hs.2 hM (abs_nonneg _) (hs.1.trans hs.2)
  have hd' := mul_le_mul_of_nonneg_left (neg_le_abs (deriv α t)) hs.1
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hr.1 hr.2) (sq_nonneg (α t))
  unfold trim
  nlinarith only [hd,hd',hp]

/-- Integration by parts only uses the smoothness of the original
signal. In particular the derivative bound is independent of the
width of the cutoff and of the number of crossings of its plateau. -/
theorem Mask.energy (h : Mask κ δ χ) (hα : ContDiff ℝ ∞ α)
    (hT : 0 ≤ T) (h₀ : α 0 = 0) (h₁ : α T = 0)
    (hM : ∀ t ∈ Icc 0 T, |deriv α t| ≤ M) :
    (∫ t, (trim χ α t - α t)^2 ∂time T) ≤ T*(δ*M) := by
  let Q := Pulse.primitive χ ∘ Pulse.primitive α
  let f := fun t => χ (Pulse.primitive α t) * α t * α t + Q t * deriv α t
  have hd := contDiff_infty_iff_deriv.mp hα
  have hf : Continuous f :=
    (((h.smooth.continuous.comp (primitive_cont hα.continuous)).mul hα.continuous).mul
      hα.continuous).add (((primitive_cont h.smooth.continuous).comp
        (primitive_cont hα.continuous)).mul hd.2.continuous)
  have hq (x : ℝ) : HasDerivAt (fun t => Q t * α t) (f x) x :=
    ((primitive_deriv h.smooth.continuous _).comp x
      (primitive_deriv hα.continuous x)).mul (hd.1 x).hasDerivAt
  have he : (∫ t in (0:ℝ)..T, f t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hq t)
      (hf.intervalIntegrable _ _),h₀,h₁,mul_zero,mul_zero,sub_self]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT]
  have hc := (((h.smooth_trim hα).continuous.sub hα.continuous).pow 2)
  refine (intervalIntegral.integral_mono_on hT (hc.intervalIntegrable _ _)
    ((hf.add (continuous_const (y := δ*M))).intervalIntegrable _ _)
    (fun x hx => h.pointwise (hM x hx))).trans ?_
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) intervalIntegrable_const,he,
    zero_add,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem trim_limit [CompactSpace A] (h : SignalsOn a T C) (ha : 0 ≤ a) (hT : 0 < T)
    (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 κ, ∃ χ, Mask κ δ χ ∧
      ∀ i, (∫ t, (trim χ (C i) t - C i t)^2 ∂time T) < ε^2 := by
  have hc : Continuous (fun z : A × ℝ => deriv (C z.1) z.2) := by
    simpa only [iteratedDeriv_one] using h.joint 1
  obtain ⟨M,hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := 0) (b := T))).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hκ
    (show 0 < ε^2/(T*(|M|+1)) by positivity))
  obtain ⟨hd,hδ'⟩ := lt_min_iff.mp hδ'
  obtain ⟨χ,hχ⟩ := Mask.exists hδ hd
  obtain ⟨J,_,hj,hi⟩ := h.common
  refine ⟨δ,⟨hδ,hd⟩,χ,hχ,fun i => ?_⟩
  have hm (t) (ht : t ∈ Icc (0:ℝ) T) : |deriv (C i) t| ≤ |M| + 1 :=
    (hM (i,t) ⟨mem_univ _,ht⟩).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have h₀ : C i 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hj (hi i h)).1.not_ge ha)
  have h₁ : C i T = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hj (hi i h)).2.false)
  exact (hχ.energy (h.smooth i) hT.le h₀ h₁ hm).trans_lt
    (by rw [mul_left_comm]; exact (lt_div_iff₀ (by positivity)).mp hδ')

end SingleControl.ClearanceBridge.Vary.Common
