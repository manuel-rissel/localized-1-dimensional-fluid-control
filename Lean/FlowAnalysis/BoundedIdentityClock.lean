module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothPulse

@[expose] public section

/-!
# An explicit globally bounded smooth clock equal to time on a larger interval

This permits global bounded-coefficient evolution without a nonsmooth clamping
at the endpoints of the return interval [-1,0]. The clock is the identity on
[-2,1] and takes values in [-3,3] on the whole real line.
-/

noncomputable section

namespace FlowAnalysis.BoundedIdentityClock

open Set

def window (t : ℝ) : ℝ := Real.smoothTransition (t + 3) * Real.smoothTransition (2 - t)

def clock (t : ℝ) : ℝ := t * window t

theorem window_contDiff : ContDiff ℝ (⊤ : ℕ∞) window :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem clock_contDiff : ContDiff ℝ (⊤ : ℕ∞) clock := contDiff_id.mul window_contDiff

theorem window_nonneg (t : ℝ) : 0 ≤ window t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem window_le_one (t : ℝ) : window t ≤ 1 := by
  calc
    window t ≤ 1 * Real.smoothTransition (2 - t) :=
      mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _)
    _ ≤ 1 := by simpa only [one_mul] using Real.smoothTransition.le_one (2 - t)

theorem window_eq_one {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 1) : window t = 1 := by
  rw [window, Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), one_mul]

theorem clock_eq_self {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 1) : clock t = t := by
  rw [clock, window_eq_one ht, mul_one]

theorem window_eq_zero_left {t : ℝ} (ht : t ≤ -3) : window t = 0 := by
  rw [window, Real.smoothTransition.zero_of_nonpos (show t + 3 ≤ 0 by linarith), zero_mul]

theorem window_eq_zero_right {t : ℝ} (ht : 2 ≤ t) : window t = 0 := by
  rw [window, Real.smoothTransition.zero_of_nonpos (show 2 - t ≤ 0 by linarith), mul_zero]

theorem clock_mem_Icc (t : ℝ) : clock t ∈ Icc (-3 : ℝ) 3 := by
  by_cases hl : t ≤ -3
  · simp only [clock, window_eq_zero_left hl, mul_zero, mem_Icc]
    norm_num
  by_cases hr : 2 ≤ t
  · simp only [clock, window_eq_zero_right hr, mul_zero, mem_Icc]
    norm_num
  have ht : |t| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h : |clock t| ≤ 3 := by
    rw [clock, abs_mul, abs_of_nonneg (window_nonneg t)]
    exact (mul_le_mul_of_nonneg_left (window_le_one t) (abs_nonneg t)).trans
      (by simpa only [mul_one] using ht)
  exact abs_le.mp h

@[simp] theorem clock_zero : clock 0 = 0 := clock_eq_self (by norm_num)

theorem clock_eq_self_return {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) : clock t = t :=
  clock_eq_self ⟨by linarith [ht.1], by linarith [ht.2]⟩

end FlowAnalysis.BoundedIdentityClock
