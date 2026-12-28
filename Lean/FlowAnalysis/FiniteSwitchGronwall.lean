module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FiniteSwitchCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Gronwall comparison through finitely many switching times

Continuity at the switching times is enough. The differential inequality
is required only on the open interval outside the finite switching set.
The finite-switch fundamental theorem proves the integrating-factor
comparison without assuming absolute continuity or a bound on both signs
of the derivative.
-/

noncomputable section

namespace FlowAnalysis.FiniteSwitchGronwall

open Set MeasureTheory

theorem endpoint_le_of_derivative_nonpos (S : Finset ℝ)
    {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, t ∉ S → f' t ≤ 0) :
    f b ≤ f a := by
  have hftc := FiniteSwitchCalculus.integral_derivative_eq_sub_of_upper_bound
    S hab hc hd hb
  have hi : (∫ t in a..b, f' t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    apply integral_nonpos_of_ae
    have hs : ∀ᵐ t ∂volume.restrict (Ioo a b), t ∉ (S : Set ℝ) :=
      S.finite_toSet.countable.ae_notMem _
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hs] with t ht hs
    exact hb t ht hs
  linarith

/-- Scalar Gronwall with finitely many derivative exceptions. The initial
value and coefficient may be arbitrary real numbers. -/
theorem endpoint_le_exp_mul (S : Finset ℝ)
    {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, t ∉ S → f' t ≤ C * f t) :
    f b ≤ Real.exp (C * (b - a)) * f a := by
  let g : ℝ → ℝ := fun t => Real.exp (-(C * (t - a))) * f t
  let g' : ℝ → ℝ := fun t =>
    Real.exp (-(C * (t - a))) * (f' t - C * f t)
  have hgc : ContinuousOn g (Icc a b) :=
    (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_id.sub continuous_const)).neg)).continuousOn.mul hc
  have hgd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt g (g' t) t := by
    intro t ht hs
    have he := ((((hasDerivAt_id t).sub_const a).const_mul C).neg).exp
    convert he.fun_mul (hd t ht hs) using 1 <;> try rfl
    dsimp [g, g']
    ring
  have hgb : ∀ t ∈ Ioo a b, t ∉ S → g' t ≤ 0 := by
    intro t ht hs
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hb t ht hs))
  have h := endpoint_le_of_derivative_nonpos S hab hgc hgd hgb
  change Real.exp (-(C * (b - a))) * f b ≤ Real.exp (-(C * (a - a))) * f a at h
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul] at h
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (C * (b - a))).le
  simpa only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    using hmul

/-- A nonnegative continuous energy starting at zero remains zero under
a homogeneous Gronwall inequality, including at every switching time. -/
theorem eq_zero_of_initial_zero (S : Finset ℝ)
    {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, t ∉ S → f' t ≤ C * f t)
    (ha : f a = 0) (hn : 0 ≤ f b) : f b = 0 := by
  have h := endpoint_le_exp_mul S hab hc hd hb
  rw [ha, mul_zero] at h
  exact le_antisymm h hn

end FlowAnalysis.FiniteSwitchGronwall
