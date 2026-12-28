module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FiniteSwitchGronwall

@[expose] public section

/-!
# Gronwall with an integrable, possibly initially singular coefficient

The comparison coefficient is integrable on the closed interval and
continuous at interior times outside the finite switching set. It need not
be bounded near either endpoint. Its time integral is used as the
integrating factor, and the finite-switch monotonicity theorem crosses the
switches without an absolute-continuity premise for the compared energy.
-/

noncomputable section

set_option maxHeartbeats 800000

namespace FlowAnalysis.IntegrableCoefficientGronwall

open Set Filter MeasureTheory
open scoped Topology

/-- Genuine Gronwall comparison with the exponential of the coefficient's
actual time integral. Endpoint singularities are allowed. -/
theorem endpoint_le_exp_integral (S : Finset ℝ)
    {f f' A : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t)
    (hA : IntegrableOn A (Icc a b))
    (hAc : ∀ t ∈ Ioo a b, t ∉ S → ContinuousAt A t)
    (hbound : ∀ t ∈ Ioo a b, t ∉ S → f' t ≤ A t * f t) :
    f b ≤ Real.exp (∫ t in a..b, A t) * f a := by
  let P : ℝ → ℝ := fun t => ∫ s in a..t, A s
  have hPc : ContinuousOn P (Icc a b) := by
    have hAu : IntegrableOn A (uIcc a b) volume := by
      rwa [uIcc_of_le hab]
    have hc := intervalIntegral.continuousOn_primitive_interval
      (f := A) (a := a) (b := b) (μ := volume) hAu
    rw [uIcc_of_le hab] at hc
    exact hc
  have hPd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt P (A t) t := by
    intro t ht hs
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
        (hA.mono_set (Icc_subset_Icc le_rfl ht.2.le))
    · exact ⟨Icc a b, Icc_mem_nhds ht.1 ht.2, hA.aestronglyMeasurable⟩
    · exact hAc t ht hs
  let g : ℝ → ℝ := fun t => Real.exp (-P t) * f t
  let g' : ℝ → ℝ := fun t => Real.exp (-P t) * (f' t - A t * f t)
  have hgc : ContinuousOn g (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hPc.neg).mul hf
  have hgd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt g (g' t) t := by
    intro t ht hs
    have he := (hPd t ht hs).neg.exp
    convert he.mul (hderiv t ht hs) using 1
    dsimp [g, g']
    ring
  have hgb : ∀ t ∈ Ioo a b, t ∉ S → g' t ≤ 0 := by
    intro t ht hs
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hbound t ht hs))
  have h := FiniteSwitchGronwall.endpoint_le_of_derivative_nonpos S hab hgc hgd hgb
  change Real.exp (-P b) * f b ≤ Real.exp (-P a) * f a at h
  have hPa : P a = 0 := intervalIntegral.integral_same
  rw [hPa, neg_zero, Real.exp_zero, one_mul] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (P b)).le
  simpa only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] using hm

/-- A nonnegative energy with zero initial trace stays zero even when its
comparison coefficient is unbounded near the rough initial time. -/
theorem eq_zero_of_initial_zero (S : Finset ℝ)
    {f f' A : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t)
    (hA : IntegrableOn A (Icc a b))
    (hAc : ∀ t ∈ Ioo a b, t ∉ S → ContinuousAt A t)
    (hbound : ∀ t ∈ Ioo a b, t ∉ S → f' t ≤ A t * f t)
    (hstart : f a = 0) (hnonneg : 0 ≤ f b) : f b = 0 := by
  have h := endpoint_le_exp_integral S hab hf hderiv hA hAc hbound
  rw [hstart, mul_zero] at h
  exact le_antisymm h hnonneg

/-- The conclusion holds at every time, including all switching times. -/
theorem eq_zero_on_interval (S : Finset ℝ)
    {f f' A : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t)
    (hA : IntegrableOn A (Icc a b))
    (hAc : ∀ t ∈ Ioo a b, t ∉ S → ContinuousAt A t)
    (hbound : ∀ t ∈ Ioo a b, t ∉ S → f' t ≤ A t * f t)
    (hstart : f a = 0) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ f t) :
    ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  apply eq_zero_of_initial_zero S ht.1 (hf.mono hsub)
    (fun q hq hs => hderiv q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs)
    (hA.mono_set hsub)
    (fun q hq hs => hAc q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs)
    (fun q hq hs => hbound q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs) hstart
  exact hnonneg t ht

end FlowAnalysis.IntegrableCoefficientGronwall
