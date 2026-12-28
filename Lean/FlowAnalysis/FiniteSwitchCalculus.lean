module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Automatic integrability across finitely many derivative exceptions

For a continuous real curve whose actual derivative exists away from a
finite set, a nonnegative derivative is integrable. Splitting at each
exception reduces this to the proved one-interval theorem. An upper bound
on the derivative therefore also gives integrability and the exact
fundamental theorem of calculus, without an absolute-continuity assumption.
-/

noncomputable section

namespace FlowAnalysis.FiniteSwitchCalculus

open Set MeasureTheory

theorem intervalIntegrable_nonneg_derivative (S : Finset ℝ)
    {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Ioo a b, t ∉ S → 0 ≤ f' t) :
    IntervalIntegrable f' volume a b := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · simpa only [uIcc_of_le hab] using hc
    · rw [min_eq_left hab, max_eq_right hab]
      exact fun t ht => hd t ht (by simp)
    · rw [min_eq_left hab, max_eq_right hab]
      exact fun t ht => hp t ht (by simp)
  | @insert c S hcS ih =>
    by_cases hcint : c ∈ Ioo a b
    · have hl : IntervalIntegrable f' volume a c := by
        apply ih hcint.1.le (hc.mono (Icc_subset_Icc le_rfl hcint.2.le))
        · intro t ht hs
          exact hd t ⟨ht.1, lt_trans ht.2 hcint.2⟩ (by simp [Finset.mem_insert, ne_of_lt ht.2, hs])
        · intro t ht hs
          exact hp t ⟨ht.1, lt_trans ht.2 hcint.2⟩ (by simp [Finset.mem_insert, ne_of_lt ht.2, hs])
      have hr : IntervalIntegrable f' volume c b := by
        apply ih hcint.2.le (hc.mono (Icc_subset_Icc hcint.1.le le_rfl))
        · intro t ht hs
          exact hd t ⟨lt_trans hcint.1 ht.1, ht.2⟩ (by simp [Finset.mem_insert, ne_of_gt ht.1, hs])
        · intro t ht hs
          exact hp t ⟨lt_trans hcint.1 ht.1, ht.2⟩ (by simp [Finset.mem_insert, ne_of_gt ht.1, hs])
      exact hl.trans hr
    · apply ih hab hc
      · intro t ht hs
        have hne : t ≠ c := by rintro rfl; exact hcint ht
        exact hd t ht (by simp [Finset.mem_insert, hne, hs])
      · intro t ht hs
        have hne : t ≠ c := by rintro rfl; exact hcint ht
        exact hp t ht (by simp [Finset.mem_insert, hne, hs])

theorem intervalIntegrable_derivative_of_upper_bound (S : Finset ℝ)
    {f f' : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, t ∉ S → f' t ≤ K) :
    IntervalIntegrable f' volume a b := by
  have hi := intervalIntegrable_nonneg_derivative S hab
    ((continuous_const.mul continuous_id).continuousOn.sub hc)
    (fun t ht hs => by
      simpa only [mul_one, Pi.sub_def, Pi.mul_def, id_eq] using
        ((hasDerivAt_id t).const_mul K).sub (hd t ht hs))
    (fun t ht hs => sub_nonneg.mpr (hb t ht hs))
  have h := (intervalIntegrable_const (c := K) (μ := volume) (a := a) (b := b)).sub hi
  simpa only [Pi.sub_def, sub_sub_cancel] using h

theorem integral_derivative_eq_sub_of_upper_bound (S : Finset ℝ)
    {f f' : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, t ∉ S → f' t ≤ K) :
    (∫ t in a..b, f' t) = f b - f a :=
  integral_eq_of_hasDerivAt_off_countable_of_le f f' hab S.finite_toSet.countable hc
    (fun t ht => hd t ht.1 ht.2)
    (intervalIntegrable_derivative_of_upper_bound S hab hc hd hb)

end FlowAnalysis.FiniteSwitchCalculus
