module
public import SingleControl.AppendixEstimatesCompact
public import PDE.Analysis.Evolution.Time.WeakDerivative.AbsolutelyContinuous
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Compactly supported time primitives and tests. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f g : ℝ → E} {φ ψ : ℝ → ℝ}

structure Test (a b : ℝ) (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ Ioo a b

theorem Test.antiderivative (h : Test a b φ) (hz : (∫ t, φ t) = 0) :
    ∃ ψ : ℝ → ℝ, Test a b ψ ∧ deriv ψ = φ := by
  let ψ (t : ℝ) := ∫ r in a..t, φ r
  have hc := h.smooth.continuous
  have hd (t : ℝ) : HasDerivAt ψ (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt
  have he : deriv ψ = φ := funext (fun t => (hd t).deriv)
  have hg : ContDiff ℝ ∞ ψ :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,he.symm ▸ h.smooth⟩
  have hh : IsCompact (tsupport φ) := h.compact
  rcases (tsupport φ).eq_empty_or_nonempty with hh'|hne
  · have ho : φ = 0 := by
      ext t
      exact not_not.mp (fun ht => Set.notMem_empty t (hh' ▸
        (subset_closure (s := Function.support φ) (show t ∈ Function.support φ from ht))))
    refine ⟨ψ,⟨hg,?_,?_⟩,he⟩ <;> simp [ψ,ho,HasCompactSupport]
  obtain ⟨x,hx⟩ := hh.exists_isLeast hne
  obtain ⟨y,hy⟩ := hh.exists_isGreatest hne
  have hs : tsupport ψ ⊆ Icc x y := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra ht'
    apply ht
    rcases not_and_or.mp ht' with h₁|h₂
    · have hta : t < x := lt_of_not_ge h₁
      have ha := (h.support hx.1).1
      have hg' : EqOn φ 0 (uIcc a t) := by
        intro r hr
        exact not_not.mp (fun h => (not_le.mpr (hr.2.trans_lt (max_lt ha hta)))
          (hx.2 (subset_closure (show r ∈ Function.support φ from h))))
      change (∫ r in a..t, φ r) = _
      rw [intervalIntegral.integral_congr hg']
      simp
    · have hyt : y < t := lt_of_not_ge h₂
      exact (intervalIntegral.integral_eq_integral_of_support_subset (fun r hr =>
        ⟨(h.support (subset_closure hr)).1,(hy.2 (subset_closure hr)).trans hyt.le⟩)).trans hz
  exact ⟨ψ,⟨hg,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Icc_subset_Ioo (h.support hx.1).1 (h.support hy.1).2)⟩,he⟩

theorem Test.integrable (h : Test a b φ) : Integrable φ volume :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem Test.scale (h : Test a b φ) (c : ℝ) : Test a b (c • φ) :=
  ⟨contDiff_const.smul h.smooth,h.compact.smul_left,
    (tsupport_smul_subset_right (fun _ : ℝ => c) φ).trans h.support⟩

theorem Test.sub (h : Test a b φ) (k : Test a b ψ) : Test a b (φ - ψ) :=
  ⟨h.smooth.sub k.smooth,h.compact.sub k.compact,
    (tsupport_sub _ _).trans (union_subset h.support k.support)⟩

theorem unit_test (hab : a < b) : ∃ ψ : ℝ → ℝ, Test a b ψ ∧ (∫ t, ψ t) = 1 := by
  have h : ∃ ψ, Test a b ψ ∧ (∫ t, ψ t) ≠ 0 := by
    by_contra! hn
    have he := (isOpen_Ioo (a := a) (b := b)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := volume) ((continuous_const (y := (1:ℝ))).locallyIntegrable.locallyIntegrableOn _)
      (by
        intro g hg hc hs
        simpa using hn g ⟨hg,hc,hs⟩)
    have h₁ : volume (Ioo a b) = 0 := measure_eq_zero_iff_ae_notMem.mpr
      (he.mono fun _ ht h => one_ne_zero (ht h))
    rw [Real.volume_Ioo] at h₁
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h₁
  obtain ⟨φ,hφ,h⟩ := h
  refine ⟨_,hφ.scale (∫ t, φ t)⁻¹,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,inv_mul_cancel₀ h]

end SingleControl.AppendixEstimates
