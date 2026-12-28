module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.AveragedEnergyStart
public import FlowAnalysis.ContinuousCoefficientEnergyBounds

@[expose] public section

/-!
# Positive-delay energy and dissipation from integral budgets

For E′+νD≤(α+βq)E+B, an integral bound on E supplies a controlled
starting time before the delay. The established integrating-factor
estimate then gives delayed uniform energy and dissipation bounds.
No bound on E at the original initial time occurs in the conclusion.
-/

noncomputable section

namespace FlowAnalysis.DelayedCoefficientEnergyBounds

open Set MeasureTheory AveragedEnergyStart ContinuousCoefficientEnergyBounds

def delayedBound (a b c α β B I J : ℝ) : ℝ :=
  Real.exp ((α + 1) * (b - a) + β * J) * (I / (c - a) + B)

theorem delayedBound_nonneg {a b c α β B I J : ℝ}
    (hac : a ≤ c) (hI : 0 ≤ I) (hB : 0 ≤ B) : 0 ≤ delayedBound a b c α β B I J := by
  unfold delayedBound
  exact mul_nonneg (Real.exp_pos _).le
    (add_nonneg (div_nonneg hI (sub_nonneg.mpr hac)) hB)

theorem delayed_energy_le {E E' D q : ℝ → ℝ} {a b c α β B I J ν : ℝ}
    (hac : a < c) (hcb : c ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hB : 0 ≤ B) (hI : 0 ≤ I) (hν : 0 ≤ ν)
    (hEc : ContinuousOn E (Icc a b)) (hqc : ContinuousOn q (Icc a b))
    (hEn : ∀ t ∈ Icc a b, 0 ≤ E t) (hDn : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hqn : ∀ t ∈ Icc a b, 0 ≤ q t)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hineq : ∀ t ∈ Ioo a b, E' t + ν * D t ≤ (α + β * q t) * E t + B)
    (henergy : (∫ t in a..b, E t) ≤ I) (hcoefficient : (∫ t in a..b, q t) ≤ J) :
    ∀ t ∈ Icc c b, E t ≤ delayedBound a b c α β B I J := by
  obtain ⟨s, hs, hsmall⟩ := exists_early_controlled_value hac hcb hEc hEn henergy
  have hsb : s ≤ b := hs.2.trans hcb
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  have hsubo : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo hs.1 le_rfl
  have hstart : 0 ≤ I / (c - a) := div_nonneg hI (sub_nonneg.mpr hac.le)
  have hqbudget : (∫ t in s..b, q t) ≤ J :=
    (subinterval_integral_le hqc hqn hs.1 hsb le_rfl).trans hcoefficient
  have hbound := energy_le hsb hα hβ hB hstart hν (hEc.mono hsub) (hqc.mono hsub)
    (fun t ht => hEn t (hsub ht)) (fun t ht => hDn t (hsub ht))
    (fun t ht => hqn t (hsub ht)) (fun t ht => hderiv t (hsubo ht))
    (fun t ht => hineq t (hsubo ht)) hsmall hqbudget
  intro t ht
  apply (hbound t ⟨hs.2.trans ht.1, ht.2⟩).trans
  unfold bound delayedBound
  apply mul_le_mul_of_nonneg_right _ (add_nonneg hstart hB)
  apply Real.exp_le_exp.mpr
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 b)
    (by linarith : 0 ≤ α + 1)) le_rfl

theorem delayed_dissipation_integral_le {E E' D q : ℝ → ℝ}
    {a b c α β B I J ν : ℝ}
    (hac : a < c) (hcb : c ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hB : 0 ≤ B) (hI : 0 ≤ I) (hν : 0 < ν)
    (hEc : ContinuousOn E (Icc a b)) (hDc : ContinuousOn D (Icc a b))
    (hqc : ContinuousOn q (Icc a b))
    (hEn : ∀ t ∈ Icc a b, 0 ≤ E t) (hDn : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hqn : ∀ t ∈ Icc a b, 0 ≤ q t)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hineq : ∀ t ∈ Ioo a b, E' t + ν * D t ≤ (α + β * q t) * E t + B)
    (henergy : (∫ t in a..b, E t) ≤ I) (hcoefficient : (∫ t in a..b, q t) ≤ J) :
    (∫ t in c..b, D t) ≤
      dissipationBudget c b α β B (delayedBound a b c α β B I J) J ν := by
  have hsup := delayed_energy_le hac hcb hα hβ hB hI hν.le hEc hqc hEn hDn hqn
    hderiv hineq henergy hcoefficient
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
  have hsubo : Ioo c b ⊆ Ioo a b := Ioo_subset_Ioo hac.le le_rfl
  exact dissipation_integral_le hcb hα hβ hB (delayedBound_nonneg hac.le hI hB) hν
    (hEc.mono hsub) (hDc.mono hsub) (hqc.mono hsub)
    (fun t ht => hEn t (hsub ht)) (fun t ht => hDn t (hsub ht))
    (fun t ht => hqn t (hsub ht)) (fun t ht => hderiv t (hsubo ht))
    (fun t ht => hineq t (hsubo ht)) (hsup c ⟨le_rfl, hcb⟩)
    ((subinterval_integral_le hqc hqn hac.le hcb le_rfl).trans hcoefficient)

end FlowAnalysis.DelayedCoefficientEnergyBounds
