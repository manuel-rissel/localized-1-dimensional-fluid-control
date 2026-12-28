module
public import SingleControl.ListCutoffFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform control of the correction on the full time axis -/
@[expose] public noncomputable section
namespace SingleControl.Joint.Trim
open Filter Set MeasureTheory Function SingleControl.Pulse
open scoped Topology ContDiff

variable {S : Finset ℝ} {T b ε M : ℝ} {a : ℝ → ℝ} (u : Hole S ε) (r : Refund S T b)

theorem prim_bound (ha : Integrable a) (t : ℝ) :
    ‖primitive a t‖ ≤ ∫ s : ℝ, ‖a s‖ :=
  intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_le_integral ha.norm (.of_forall fun _ => norm_nonneg _))

theorem lost_int (ha : Continuous a) (hc : HasCompactSupport a) :
    Integrable (lost u a) :=
  (lost_cont u ha).integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset hc (isClosed_tsupport _) tsupport_mul_subset_left)

theorem lost_bound (hm : ∀ t, ‖a t‖ ≤ M) :
    (∫ t : ℝ, ‖lost u a t‖) ≤ M*ε := by
  have hz : ∀ t ∉ u.U, ‖lost u a t‖ = 0 := by
    intro t ht
    rw [← u.supp,notMem_support] at ht
    simp [lost,ht]
  have he : 0 < ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt u.small)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hs := u.small.trans_le le_top
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const hs (C := M) ?_).trans ?_
  · intro x _
    rw [norm_norm, lost, Pi.mul_apply,norm_mul,Real.norm_of_nonneg (u.bound x).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (u.bound x).2).trans (hm _)
  · apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (hm 0))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top u.small.le).trans
      (ENNReal.toReal_ofReal he.le).le

theorem diff_int (ha : Continuous a) (hc : HasCompactSupport a) :
    Integrable (adjust u r a - a) := by
  rw [diff]
  exact ((r.smooth.continuous.integrable_of_hasCompactSupport r.compact).const_mul _).sub
    (lost_int u ha hc)

theorem diff_bound (ha : Continuous a) (hc : HasCompactSupport a) (hm : ∀ t, ‖a t‖ ≤ M) :
    (∫ t : ℝ, ‖(adjust u r a - a) t‖) ≤ 2*(M*ε) := by
  have hl := lost_int u ha hc
  have h := lost_bound u hm
  let d := primitive (lost u a) T
  have hf := (r.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) r.compact).norm.const_mul ‖d‖
  have hi := (diff_int u r ha hc).norm
  refine (integral_mono hi (hf.add hl.norm) (fun x => ?_)).trans ?_
  · rw [diff, Pi.sub_apply]
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,norm_mul] using
      (norm_sub_le (d * r.f x) (lost u a x))
  · simp only [Pi.add_apply]
    rw [integral_add hf hl.norm,integral_const_mul,r.norm,mul_one,two_mul]
    exact add_le_add ((prim_bound hl T).trans h) h

theorem adjust_bound {C : ℝ} (hr : ∀ t, ‖r.f t‖ ≤ C)
    (ha : Continuous a) (hc : HasCompactSupport a) (hm : ∀ t, ‖a t‖ ≤ M)
    (hsmall : M*ε*C ≤ 1) (t : ℝ) : ‖adjust u r a t‖ ≤ M+1 := by
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ ?_
  · change ‖a t * (1-u.u t)‖ ≤ M
    rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (u.bound t).2)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (u.bound t).1)).trans (hm t)
  · rw [Pi.smul_apply, norm_smul]
    have h := (prim_bound (lost_int u ha hc) T).trans (lost_bound u hm)
    exact (mul_le_mul h (hr _) (norm_nonneg _) ((norm_nonneg _).trans h)).trans hsmall

theorem squared {f : ℝ → ℝ} {C : ℝ} (hf : Integrable f) (hC : ∀ t, ‖f t‖ ≤ C) (T : ℝ) :
    (∫ t in Icc 0 T, ‖f t‖^2) ≤ C * ∫ t : ℝ, ‖f t‖ := by
  have h : ∀ t, ‖f t‖^2 ≤ C * ‖f t‖ :=
    fun t => by rw [sq]; exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
  have hi := hf.norm.const_mul C
  have hg : Integrable (fun t => ‖f t‖^2) := hi.mono'
    (hf.aestronglyMeasurable.norm.pow 2)
    (.of_forall fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h t)
  rw [← integral_const_mul]
  exact (setIntegral_le_integral hg (.of_forall fun _ => sq_nonneg _)).trans
    (integral_mono hg hi h)

end SingleControl.Joint.Trim

