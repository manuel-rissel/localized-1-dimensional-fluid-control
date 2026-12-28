module

public import Boundary.Layers
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.LinearCombination

/-!
# Radius of a moving tube

The integrating factor for the radius equation grows by at most
`exp ((3 + L) * S)` on any subinterval. The error budget below leaves
at least half the initial radius in these weighted coordinates.
-/

@[expose] public section
namespace LocalizedBoundary
open Set MeasureTheory

/-- A single constant controls both the admissible accumulated error and
the minimum radius, independently of the starting time and initial width. -/
theorem tube_radius {S L : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L) :
    let c := Real.exp (-((3+L)*S)) / 2
    0 < c ∧ c ≤ 1 ∧ ∀ {a b q : ℝ}, 0 ≤ a → a ≤ b → b ≤ S → 0 < q →
    ∀ {e : ℝ → ℝ}, IntegrableOn e (Icc a b) →
      (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ e t) → (∫ t in a..b, e t) ≤ c * q →
      ∃ r : ℝ → ℝ, AbsolutelyContinuousOnInterval r a b ∧ ContinuousOn r (Icc a b) ∧
        r a = q ∧ (∀ t ∈ Icc a b, c * q ≤ r t ∧ r t ≤ q) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt r (-(3 + L) * r t - e t) t) := by
  let K := 3 + L
  have hK : 0 ≤ K := add_nonneg (by norm_num) hL
  have hc := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hK hS))
  refine ⟨half_pos (Real.exp_pos _), by dsimp [K] at *; linarith, ?_⟩
  intro a b q ha hab hb hq e he hn hsmall
  let f (s : ℝ) := e s * Real.exp (K * (s-a))
  let I (t : ℝ) := ∫ s in a..t, f s
  let r (t : ℝ) := Real.exp (-(K * (t-a))) * (q - I t)
  have hf : IntervalIntegrable f volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact he.mul_continuousOn (by fun_prop) isCompact_Icc
  have hf₀ : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ f t := by
    filter_upwards [hn] with t ht using mul_nonneg ht (Real.exp_pos _).le
  have htime (t : ℝ) (ht : t ∈ Icc a b) : K * (t-a) ≤ K*S :=
    mul_le_mul_of_nonneg_left ((sub_le_self t ha).trans (ht.2.trans hb)) hK
  have hbudget : I b ≤ q / 2 := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr he
    calc
      I b ≤ ∫ t in a..b, Real.exp (K*S) * e t := by
        apply intervalIntegral.integral_mono_ae_restrict hab hf (hi.const_mul _)
        filter_upwards [hn, ae_restrict_mem measurableSet_Icc] with t ht hmem
        unfold f
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (htime t hmem)) ht
      _ = Real.exp (K*S) * ∫ t in a..b, e t := intervalIntegral.integral_const_mul _ _
      _ ≤ Real.exp (K*S) * (Real.exp (-(K*S)) / 2 * q) :=
        mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
      _ = q / 2 := by
        rw [← mul_assoc, ← mul_div_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        ring
  have hI : AbsolutelyContinuousOnInterval I a b :=
    hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hr : AbsolutelyContinuousOnInterval r a b := by
    have hE : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-(K * (t-a)))) := by fun_prop
    exact hE.contDiffOn.absolutelyContinuousOnInterval.mul
      ((ContDiffOn.absolutelyContinuousOnInterval (f := fun _ => q) contDiffOn_const).sub hI)
  refine ⟨r,hr,by simpa only [uIcc_of_le hab] using hr.continuousOn,by simp [r,I],?_,?_⟩
  · intro t ht
    have h₀ : 0 ≤ I t := intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hf₀)
    have h₁ : I t ≤ q / 2 :=
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hf₀) hf).trans hbudget
    constructor
    · rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (htime t ht))) (by linarith)
        (half_pos hq).le (Real.exp_pos _).le
    · have hx := Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hK (sub_nonneg.mpr ht.1)))
      exact (mul_le_mul_of_nonneg_left (sub_le_self q h₀) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left hq.le hx)
  · filter_upwards [ae_restrict_of_ae hf.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Icc] with t hd ht
    have hIt : HasDerivAt I (f t) t := hd (by rwa [uIcc_of_le hab]) a left_mem_uIcc
    have hEt := (((hasDerivAt_id' t).sub_const a).const_mul K).neg.exp
    have hcancel : Real.exp (-(K*(t-a))) * Real.exp (K*(t-a)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    apply (hEt.mul (hIt.const_sub q)).congr_deriv
    change _ = -K * r t - e t
    simp only [r, f, Pi.neg_apply]
    linear_combination -e t * hcancel

end LocalizedBoundary
