module
public import SingleControl.NormalMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Calibration of the cubic gain -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter SingleControl.Pulse SingleControl.Cone.Transition
open scoped Topology ContDiff

def accrued := primitive moment
def gain := accrued 1

theorem moment_continuous : Continuous moment := by
  let g (r : ℝ) := ψ r ^ 2
  have hg : Continuous g := smooth.continuous.pow 2
  have h₁ : Continuous (primitive g) := intervalIntegral.continuous_primitive
    hg.intervalIntegrable 0
  have h₂ : Continuous (primitive (fun t => g t * P t)) := intervalIntegral.continuous_primitive
    (hg.mul P_continuous).intervalIntegrable 0
  have h : moment = fun t => primitive g t * P t - primitive (fun r => g r * P r) t := by
    funext t
    simp only [moment,mul_sub]
    rw [intervalIntegral.integral_sub (f := fun r => ψ r ^ 2 * P t) (g := fun r => ψ r ^ 2 * P r)
      ((hg.mul continuous_const).intervalIntegrable _ _)
      ((hg.mul P_continuous).intervalIntegrable _ _),intervalIntegral.integral_mul_const]
    rfl
  rw [h]
  exact (h₁.mul P_continuous).sub h₂

theorem moment_pos {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : 0 < moment s := by
  obtain ⟨t,ht,hst⟩ := exists_between hs.1
  have hs' := Ioc_subset_Icc_self hs
  apply intervalIntegral.integral_pos hs.1
    (((smooth.continuous.pow 2).mul (continuous_const.sub P_continuous)).continuousOn)
  · intro r hr
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (P_strict.monotoneOn
      ⟨hr.1.le,hr.2.trans hs.2⟩ hs' hr.2))
  · exact ⟨t,⟨ht.le,hst.le⟩,mul_pos (sq_pos_of_pos (pos ⟨ht,hst.trans_le hs.2⟩))
      (sub_pos.mpr (P_strict ⟨ht.le,hst.le.trans hs.2⟩ hs' hst))⟩

theorem moment_nonneg {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ moment s := by
  rcases hs.1.eq_or_lt with h|h
  · simp [← h,moment]
  exact (moment_pos ⟨h,hs.2⟩).le

theorem gain_pos : 0 < gain :=
  intervalIntegral.integral_pos zero_lt_one moment_continuous.continuousOn
    (fun _ ht => moment_nonneg (Ioc_subset_Icc_self ht)) ⟨1,⟨zero_le_one,le_rfl⟩,moment_pos ⟨zero_lt_one,le_rfl⟩⟩

theorem accrued_zero : accrued 0 = 0 := by simp [accrued,primitive]

theorem accrued_deriv (s : ℝ) : HasDerivAt accrued (moment s) s :=
  primitive_deriv moment_continuous s

theorem accrued_range {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : accrued s ∈ Icc 0 gain := by
  have hm : MonotoneOn accrued (Icc (0:ℝ) 1) := by
    intro s hs t ht hst
    rw [← sub_nonneg,← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => accrued_deriv r) (moment_continuous.intervalIntegrable s t)]
    exact intervalIntegral.integral_nonneg hst
      (fun r hr => moment_nonneg ⟨hs.1.trans hr.1,hr.2.trans ht.2⟩)
  exact ⟨accrued_zero ▸ hm (left_mem_Icc.mpr zero_le_one) hs hs.1,
    hm hs (right_mem_Icc.mpr zero_le_one) hs.2⟩

end SingleControl.Reversal
