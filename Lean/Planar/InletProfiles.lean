module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith

/-!
# The two independent profiles in arclength coordinates

This calculation needs only integrability, positivity and normalization.
It does not use the free or controlled evolution.
-/

@[expose] public section
noncomputable section
namespace Planar.Wall
open Set MeasureTheory

/-- Inlet label for a positive arclength L. -/
def label (L y : ℝ) : ℝ := 1 + y / L

/-- Label averaged against an inlet density extended by zero. -/
def average (L : ℝ) (u : ℝ → ℝ) : ℝ := ∫ y, label L y * u y

def q₀ (u v : ℝ → ℝ) (y : ℝ) : ℝ := v y - u y

def q₁ (L : ℝ) (u v : ℝ → ℝ) (y : ℝ) : ℝ := average L u * v y - label L y * u y

theorem label_range {L y : ℝ} (hL : 0 < L) (hy : y ∈ Ioo 0 L) :
    1 < label L y ∧ label L y < 2 := by
  unfold label
  constructor <;> linarith [div_pos hy.1 hL, (div_lt_one hL).mpr hy.2]

/-- A normalized density gives positive mass to its nonzero set.
Multiplying it there by a strictly positive factor preserves positivity
of the integral when the product is integrable. -/
theorem positive_integral {u w : ℝ → ℝ} (hu : Integrable u) (hm : (∫ y, u y) = 1)
    (hn : ∀ y, 0 ≤ u y) (hw : Integrable w)
    (hp : ∀ y, u y ≠ 0 → 0 < w y) (hz : ∀ y, u y = 0 → w y = 0) :
    0 < ∫ y, w y := by
  have hn' : 0 ≤ w := by
    intro y
    by_cases h : u y = 0
    · exact (hz y h).symm.le
    · exact (hp y h).le
  have hm' : 0 < ∫ y, u y := by rw [hm]; norm_num
  have hnn : 0 ≤ u := hn
  rw [integral_pos_iff_support_of_nonneg hnn hu] at hm'
  rw [integral_pos_iff_support_of_nonneg hn' hw]
  exact hm'.trans_le (measure_mono (show Function.support u ⊆ Function.support w
    from fun y hy => (hp y hy).ne'))

/-- No symmetry or smoothness is needed for the strict mean bounds.
The integrability of the weighted inlet density follows by domination. -/
theorem average_bounds {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu : Integrable u) (hm : (∫ y, u y) = 1)
    (hi : ∀ y ∈ Ioo 0 L, 0 < u y) (ho : ∀ y ∉ Ioo 0 L, u y = 0) :
    Integrable (fun y => label L y * u y) ∧ 1 < average L u ∧ average L u < 2 := by
  have hn (y : ℝ) : 0 ≤ u y := by
    by_cases hy : y ∈ Ioo 0 L
    · exact (hi y hy).le
    · exact (ho y hy).symm.le
  have hs (y : ℝ) (h : u y ≠ 0) : y ∈ Ioo 0 L := by_contra fun hy => h (ho y hy)
  have hc : Continuous (label L) := continuous_const.add (continuous_id.div_const L)
  have hw : Integrable (fun y => label L y * u y) := by
    refine (hu.const_mul (2 : ℝ)).mono' (hc.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    filter_upwards with y
    by_cases hy : y ∈ Ioo 0 L
    · obtain ⟨h₁,h₂⟩ := label_range hL hy
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith : 0 ≤ label L y) (hn y))]
      exact mul_le_mul_of_nonneg_right h₂.le (hn y)
    · simp [ho y hy]
  have hlo : 0 < ∫ y, label L y * u y - u y := by
    refine positive_integral hu hm hn (hw.sub' hu) ?_ ?_
    · intro y hy
      apply sub_pos.mpr
      simpa only [one_mul] using
        mul_lt_mul_of_pos_right (label_range hL (hs y hy)).1 (hi y (hs y hy))
    · intro y hy
      simp [hy]
  have hhi : 0 < ∫ y, 2 * u y - label L y * u y := by
    refine positive_integral hu hm hn ((hu.const_mul 2).sub' hw) ?_ ?_
    · intro y hy
      rw [← sub_mul]
      exact mul_pos (sub_pos.mpr (label_range hL (hs y hy)).2) (hi y (hs y hy))
    · intro y hy
      simp [hy]
  rw [integral_sub hw hu, hm] at hlo
  rw [integral_sub (hu.const_mul 2) hw, integral_const_mul, hm, mul_one] at hhi
  exact ⟨hw, sub_pos.mp hlo, sub_pos.mp hhi⟩

/-- The two zero fluxes and the two branches of the profile ratio for this pair.
The coordinate origin is the initial point of the inlet. The outlet can
be any disjoint nonzero set of the normalized density v. -/
theorem general_inlet {L : ℝ} (hL : 0 < L) {u v : ℝ → ℝ}
    (hu : Integrable u) (hv : Integrable v) (hm : (∫ y, u y) = 1)
    (hn : (∫ y, v y) = 1) (hi : ∀ y ∈ Ioo 0 L, 0 < u y)
    (ho : ∀ y ∉ Ioo 0 L, u y = 0) (hv₀ : ∀ y ∈ Ioo 0 L, v y = 0) :
    (1 < average L u ∧ average L u < 2) ∧
    (∫ y, q₀ u v y) = 0 ∧ (∫ y, q₁ L u v y) = 0 ∧
    (∀ y ∈ Ioo 0 L, q₁ L u v y / q₀ u v y = label L y) ∧
    (∀ y ∈ Function.support v, q₁ L u v y / q₀ u v y = average L u) ∧
    (∀ y ∈ Ioo 0 L ∪ Function.support v,
      1 < q₁ L u v y / q₀ u v y ∧ q₁ L u v y / q₀ u v y < 2) ∧
    StrictMonoOn (fun y => q₁ L u v y / q₀ u v y) (Ioo 0 L) ∧
    tsupport u = Icc 0 L := by
  obtain ⟨hw, hmean⟩ := average_bounds hL hu hm hi ho
  have hin (y : ℝ) (hy : y ∈ Ioo 0 L) : q₁ L u v y / q₀ u v y = label L y := by
    rw [q₁,q₀,hv₀ y hy,mul_zero,zero_sub,zero_sub,
      div_eq_iff (neg_ne_zero.mpr (hi y hy).ne'),mul_neg]
  have hout (y : ℝ) (hy : y ∈ Function.support v) :
      q₁ L u v y / q₀ u v y = average L u := by
    have hne : v y ≠ 0 := hy
    have hz := ho y (fun h => hne (hv₀ y h))
    rw [q₁,q₀,hz,mul_zero,sub_zero,sub_zero,mul_div_cancel_right₀ _ hne]
  refine ⟨hmean, ?_, ?_, hin, hout, ?_, ?_, ?_⟩
  · unfold q₀
    rw [integral_sub hv hu, hn, hm, sub_self]
  · unfold q₁
    rw [integral_sub (hv.const_mul _) hw, integral_const_mul, hn, mul_one]
    exact sub_self (average L u)
  · intro y hy
    rcases hy with h | h
    · rw [hin y h]
      exact label_range hL h
    · rw [hout y h]
      exact hmean
  · intro x hx y hy hxy
    change q₁ L u v x / q₀ u v x < q₁ L u v y / q₀ u v y
    rw [hin x hx, hin y hy]
    unfold label
    linarith [div_lt_div_of_pos_right hxy hL]
  · have hs : Function.support u = Ioo 0 L := by
      ext y
      exact ⟨fun h => by_contra fun e => h (ho y e), fun h => (hi y h).ne'⟩
    change closure (Function.support u) = _
    rw [hs, closure_Ioo hL.ne]

end Planar.Wall
