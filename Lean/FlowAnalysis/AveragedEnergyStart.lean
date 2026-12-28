module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Choosing a controlled initial energy after a positive delay

A continuous nonnegative energy with a bounded time integral has a point
of controlled size in every initial interval of positive length. A proved
energy propagation estimate may then start at that point. This removes
dependence on the potentially divergent higher Sobolev norm at time zero.
-/

noncomputable section

namespace FlowAnalysis.AveragedEnergyStart

open Set MeasureTheory

theorem exists_value_le_average {E : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hE : ContinuousOn E (Icc a b)) :
    ∃ s ∈ Icc a b, E s ≤ (∫ t in a..b, E t) / (b - a) := by
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hab.le) hE
  refine ⟨s, hs, (le_div_iff₀ (sub_pos.mpr hab)).mpr ?_⟩
  calc
    E s * (b - a) = ∫ _ in a..b, E s := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ t in a..b, E t := intervalIntegral.integral_mono_on hab.le
      intervalIntegrable_const (hE.intervalIntegrable_of_Icc hab.le) (fun t ht => hmin ht)

theorem subinterval_integral_le {E : ℝ → ℝ} {a b s t : ℝ}
    (hE : ContinuousOn E (Icc a b)) (hEn : ∀ x ∈ Icc a b, 0 ≤ E x)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    (∫ x in s..t, E x) ≤ ∫ x in a..b, E x := by
  apply intervalIntegral.integral_mono_interval has hst htb
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hEn x ⟨hx.1.le, hx.2⟩
  · exact hE.intervalIntegrable_of_Icc (has.trans (hst.trans htb))

/-- The chosen time is before the prescribed positive delay and depends
only on a genuine integral budget. -/
theorem exists_early_controlled_value {E : ℝ → ℝ} {a b c J : ℝ}
    (hac : a < c) (hcb : c ≤ b) (hE : ContinuousOn E (Icc a b))
    (hEn : ∀ t ∈ Icc a b, 0 ≤ E t) (hbudget : (∫ t in a..b, E t) ≤ J) :
    ∃ s ∈ Icc a c, E s ≤ J / (c - a) := by
  obtain ⟨s, hs, hsmall⟩ := exists_value_le_average hac
    (hE.mono (Icc_subset_Icc_right hcb))
  refine ⟨s, hs, hsmall.trans ?_⟩
  exact div_le_div_of_nonneg_right
    ((subinterval_integral_le hE hEn le_rfl hac.le hcb).trans hbudget) (sub_nonneg.mpr hac.le)

/-- A transition estimate proved from the differential equation can start
at the controlled average time. Its conclusion is uniform after the delay. -/
theorem delayed_bound_of_propagation {E : ℝ → ℝ} {a b c J K B : ℝ}
    (hac : a < c) (hcb : c ≤ b) (hE : ContinuousOn E (Icc a b))
    (hEn : ∀ t ∈ Icc a b, 0 ≤ E t) (hbudget : (∫ t in a..b, E t) ≤ J)
    (hK : 0 ≤ K)
    (hprop : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → E t ≤ K * (E s + B)) :
    ∀ t ∈ Icc c b, E t ≤ K * (J / (c - a) + B) := by
  obtain ⟨s, hs, hsmall⟩ := exists_early_controlled_value hac hcb hE hEn hbudget
  intro t ht
  exact (hprop s ⟨hs.1, hs.2.trans hcb⟩ t ⟨hac.le.trans ht.1, ht.2⟩
    (hs.2.trans ht.1)).trans (mul_le_mul_of_nonneg_left (add_le_add_left hsmall B) hK)

end FlowAnalysis.AveragedEnergyStart
