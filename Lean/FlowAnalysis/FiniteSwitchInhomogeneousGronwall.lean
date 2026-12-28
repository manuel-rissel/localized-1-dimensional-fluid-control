module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FiniteSwitchGronwall

@[expose] public section

/-! # Finite-switch Gronwall with a bounded additive error -/

noncomputable section

namespace FlowAnalysis.FiniteSwitchInhomogeneousGronwall

open Set

/-- A uniform forcing-error bound contributes its size times the interval
length. The conclusion includes the actual nonzero initial error. -/
theorem endpoint_le (S : Finset ℝ) {f f' : ℝ → ℝ} {a b C G : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, t ∉ S → f' t ≤ C * f t + G) :
    f b ≤ Real.exp (C * (b - a)) * (f a + G * (b - a)) := by
  let g : ℝ → ℝ := fun t => Real.exp (-(C * (t - a))) * f t - G * (t - a)
  let g' : ℝ → ℝ := fun t => Real.exp (-(C * (t - a))) * (f' t - C * f t) - G
  have hgc : ContinuousOn g (Icc a b) :=
    ((Real.continuous_exp.comp ((continuous_const.mul
      (continuous_id.sub continuous_const)).neg)).continuousOn.mul hc).sub
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hgd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt g (g' t) t := by
    intro t ht hs
    have he := ((((hasDerivAt_id t).sub_const a).const_mul C).fun_neg).exp
    convert (he.fun_mul (hd t ht hs)).fun_sub
      (((hasDerivAt_id t).sub_const a).const_mul G) using 1 <;> dsimp [g, g']
    ring
  have hgb : ∀ t ∈ Ioo a b, t ∉ S → g' t ≤ 0 := by
    intro t ht hs
    have he : Real.exp (-(C * (t - a))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hC (sub_nonneg.mpr ht.1.le)))
    have hm := mul_le_mul_of_nonneg_left (show f' t - C * f t ≤ G by linarith [hb t ht hs])
      (Real.exp_pos (-(C * (t - a)))).le
    have hmG := mul_le_mul_of_nonneg_right he hG
    dsimp only [g']
    linarith
  have h := FiniteSwitchGronwall.endpoint_le_of_derivative_nonpos S hab hgc hgd hgb
  change Real.exp (-(C * (b - a))) * f b - G * (b - a) ≤
    Real.exp (-(C * (a - a))) * f a - G * (a - a) at h
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero] at h
  have h' : Real.exp (-(C * (b - a))) * f b ≤ f a + G * (b - a) := by linarith
  have hm := mul_le_mul_of_nonneg_left h' (Real.exp_pos (C * (b - a))).le
  simpa only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] using hm

end FlowAnalysis.FiniteSwitchInhomogeneousGronwall
