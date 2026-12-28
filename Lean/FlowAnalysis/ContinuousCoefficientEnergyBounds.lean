module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.IntegrableCoefficientGronwall

@[expose] public section

/-!
# Quantitative energy and dissipation budgets from an integrable coefficient

For E′+νD ≤ (c+dq)E+B, only the actual time integral of q is needed.
The integrating factor gives a uniform energy bound. The one-sided fundamental
theorem of calculus then retains a quantitative integral bound for D, without
assuming integrability of E′ in advance.
-/

noncomputable section

namespace FlowAnalysis.ContinuousCoefficientEnergyBounds

open Set MeasureTheory

set_option maxHeartbeats 800000

def bound (a b c d B E₀ J : ℝ) : ℝ :=
  Real.exp ((c + 1) * (b - a) + d * J) * (E₀ + B)

def dissipationBudget (a b c d B E₀ J ν : ℝ) : ℝ :=
  (E₀ + bound a b c d B E₀ J * (c * (b - a) + d * J) + B * (b - a)) / ν

theorem bound_nonneg {a b c d B E₀ J : ℝ} (hE₀ : 0 ≤ E₀) (hB : 0 ≤ B) :
    0 ≤ bound a b c d B E₀ J :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg hE₀ hB)

theorem dissipationBudget_nonneg {a b c d B E₀ J ν : ℝ}
    (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hE₀ : 0 ≤ E₀) (hJ : 0 ≤ J) (hν : 0 < ν) :
    0 ≤ dissipationBudget a b c d B E₀ J ν := by
  unfold dissipationBudget
  have hK := bound_nonneg (a := a) (b := b) (c := c) (d := d) (J := J) hE₀ hB
  have hab0 := sub_nonneg.mpr hab
  positivity

private theorem prefix_integral_le {a b t : ℝ} {q : ℝ → ℝ}
    (ht : t ∈ Icc a b) (hq : ContinuousOn q (Icc a b))
    (hqn : ∀ s ∈ Icc a b, 0 ≤ q s) :
    (∫ s in a..t, q s) ≤ ∫ s in a..b, q s := by
  apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hqn s ⟨hs.1.le, hs.2⟩
  · exact hq.intervalIntegrable_of_Icc (ht.1.trans ht.2)

private theorem integral_coefficient {a b c d : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume a b) :
    (∫ s in a..b, c + d * q s) = c * (b - a) + d * ∫ s in a..b, q s := by
  rw [intervalIntegral.integral_add intervalIntegrable_const (hq.const_mul d),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul]
  ring

/-- Uniform energy depends on the integral coefficient budget, not on a
pointwise upper bound for q. -/
theorem energy_le {E E' D q : ℝ → ℝ} {a b c d B E₀ J ν : ℝ}
    (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hB : 0 ≤ B) (_hE₀ : 0 ≤ E₀)
    (hν : 0 ≤ ν) (hEc : ContinuousOn E (Icc a b)) (hqc : ContinuousOn q (Icc a b))
    (hEn : ∀ t ∈ Icc a b, 0 ≤ E t) (hDn : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hqn : ∀ t ∈ Icc a b, 0 ≤ q t)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hineq : ∀ t ∈ Ioo a b, E' t + ν * D t ≤ (c + d * q t) * E t + B)
    (hstart : E a ≤ E₀) (hbudget : (∫ t in a..b, q t) ≤ J) :
    ∀ t ∈ Icc a b, E t ≤ bound a b c d B E₀ J := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hA : ContinuousOn (fun s => c + d * q s + 1) (Icc a b) :=
    (continuousOn_const.add (continuousOn_const.mul hqc)).add continuousOn_const
  have hG := IntegrableCoefficientGronwall.endpoint_le_exp_integral (∅ : Finset ℝ) ht.1
    ((hEc.add continuousOn_const).mono hsub)
    (f := fun s => E s + B) (f' := E') (A := fun s => c + d * q s + 1)
    (fun s hs _ => (hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩).add_const B)
    (((hA.mono hsub).integrableOn_compact isCompact_Icc))
    (fun s hs _ => hA.continuousAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    (fun s hs _ => by
      have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      have h := hineq s hs'
      have hD := mul_nonneg hν (hDn s (mem_Icc_of_Ioo hs'))
      have hE := hEn s (mem_Icc_of_Ioo hs')
      have hA0 : 0 ≤ c + d * q s := add_nonneg hc (mul_nonneg hd (hqn s (mem_Icc_of_Ioo hs')))
      nlinarith)
  have hint : (∫ s in a..t, c + d * q s + 1) =
      (c + 1) * (t - a) + d * ∫ s in a..t, q s := by
    have he : (fun s => c + d * q s + 1) = fun s => (c + 1) + d * q s := by funext s; ring
    rw [he]
    exact integral_coefficient ((hqc.mono hsub).intervalIntegrable_of_Icc ht.1)
  rw [hint] at hG
  have hpre : (∫ s in a..t, q s) ≤ J := (prefix_integral_le ht hqc hqn).trans hbudget
  have he : (c + 1) * (t - a) + d * (∫ s in a..t, q s) ≤
      (c + 1) * (b - a) + d * J := by
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (by linarith))
      (mul_le_mul_of_nonneg_left hpre hd)
  calc
    E t ≤ E t + B := le_add_of_nonneg_right hB
    _ ≤ Real.exp ((c + 1) * (t - a) + d * ∫ s in a..t, q s) * (E a + B) := hG
    _ ≤ Real.exp ((c + 1) * (b - a) + d * J) * (E₀ + B) :=
      mul_le_mul (Real.exp_le_exp.mpr he) (add_le_add hstart le_rfl)
        (add_nonneg (hEn a ⟨le_rfl, hab⟩) hB) (Real.exp_pos _).le
    _ = _ := rfl

/-- The actual dissipation integral follows from the same differential
inequality and the established uniform energy bound. -/
theorem dissipation_integral_le {E E' D q : ℝ → ℝ} {a b c d B E₀ J ν : ℝ}
    (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hB : 0 ≤ B) (hE₀ : 0 ≤ E₀)
    (hν : 0 < ν) (hEc : ContinuousOn E (Icc a b)) (hDc : ContinuousOn D (Icc a b))
    (hqc : ContinuousOn q (Icc a b))
    (hEn : ∀ t ∈ Icc a b, 0 ≤ E t) (hDn : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hqn : ∀ t ∈ Icc a b, 0 ≤ q t)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hineq : ∀ t ∈ Ioo a b, E' t + ν * D t ≤ (c + d * q t) * E t + B)
    (hstart : E a ≤ E₀) (hbudget : (∫ t in a..b, q t) ≤ J) :
    (∫ t in a..b, D t) ≤ dissipationBudget a b c d B E₀ J ν := by
  let K := bound a b c d B E₀ J
  have hK : 0 ≤ K := bound_nonneg hE₀ hB
  have hsup := energy_le hab hc hd hB hE₀ hν.le hEc hqc hEn hDn hqn hderiv hineq hstart hbudget
  have hAc : ContinuousOn (fun t => c + d * q t) (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul hqc)
  have hφc : ContinuousOn (fun t => (c + d * q t) * K + B - ν * D t) (Icc a b) :=
    ((hAc.mul continuousOn_const).add continuousOn_const).sub (continuousOn_const.mul hDc)
  have hFTC := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hEc
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    (hφc.integrableOn_compact isCompact_Icc)
    (fun t ht => by
      have h := hineq t ht
      have hmul := mul_le_mul_of_nonneg_left (hsup t (mem_Icc_of_Ioo ht))
        (add_nonneg hc (mul_nonneg hd (hqn t (mem_Icc_of_Ioo ht))))
      change E' t ≤ (c + d * q t) * K + B - ν * D t
      linarith)
  have hAi := hAc.intervalIntegrable_of_Icc (μ := volume) hab
  have hDi := hDc.intervalIntegrable_of_Icc (μ := volume) hab
  rw [intervalIntegral.integral_sub ((hAi.mul_const K).add intervalIntegrable_const) (hDi.const_mul ν),
    intervalIntegral.integral_add (hAi.mul_const K) intervalIntegrable_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    integral_coefficient (hqc.intervalIntegrable_of_Icc hab)] at hFTC
  simp only [smul_eq_mul] at hFTC
  unfold dissipationBudget
  apply (le_div_iff₀ hν).mpr
  have hq := mul_le_mul_of_nonneg_left hbudget hd
  have hqK := mul_le_mul_of_nonneg_right hq hK
  have hEb := hEn b ⟨hab, le_rfl⟩
  change (∫ t in a..b, D t) * ν ≤ E₀ + K * (c * (b - a) + d * J) + B * (b - a)
  nlinarith

end FlowAnalysis.ContinuousCoefficientEnergyBounds
