module
public import SingleControl.PulseCell
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A maximum principle for the half-line cell

The comparison is proved directly on compact rectangles. A spatial
tail bound controls the artificial end of each rectangle. The growth
constant in the resulting estimate does not depend on the tail bound.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology Real

theorem left_time {f : ℝ → ℝ} {s a : ℝ} (hs : 0 < s)
    (hm : ∀ t ∈ Icc 0 s, f t ≤ f s) (hd : HasDerivAt f a s) : 0 ≤ a := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [Icc_mem_nhdsLT hs] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm t ht)) (sub_nonpos.mpr ht.2)

theorem second_max {f g : ℝ → ℝ} {x R a : ℝ} (hx : x ∈ Ioo (0:ℝ) R)
    (hm : IsMaxOn f (Icc 0 R) x) (hc : Continuous f)
    (hd : ∀ y ∈ Ioo (0:ℝ) R, HasDerivAt f (g y) y) (hdd : HasDerivAt g a x) :
    g x = 0 ∧ a ≤ 0 := by
  have hg := (hm.isLocalMax (Icc_mem_nhds hx.1 hx.2)).hasDerivAt_eq_zero (hd x hx)
  refine ⟨hg,le_of_not_gt fun hp => ?_⟩
  have h₁ := (hasDerivAt_iff_tendsto_slope_left_right.mp hdd).2.eventually (lt_mem_nhds hp)
  obtain ⟨z,hz,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (inter_mem h₁ (Ioo_mem_nhdsGT hx.2))
  have hzR := (hsub (right_mem_Ioc.mpr hz.out)).2.2
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f g hz.out hc.continuousOn
    (fun y hy => hd y ⟨hx.1.trans hy.1,hy.2.trans hzR⟩)
  have hs : 0 < slope g x y := (hsub (Ioo_subset_Ioc_self hy)).1
  rw [slope_def_field,hg,sub_zero,he] at hs
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm ⟨hx.1.le.trans hz.out.le,hzR.le⟩))
      (sub_nonneg.mpr hz.out.le)) (sub_nonneg.mpr hy.1.le))) hs

/-- Only the differential inequality at spatial critical points is needed. -/
theorem maximum_halfline {u uz : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry u))
    (hi : ∀ z : ℝ, 0 ≤ z → u 0 z ≤ 0)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, u t 0 ≤ 0)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc (0:ℝ) 1, u t R < ε)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z → HasDerivAt (u t) (uz t z) z)
    (hp : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z → uz t z = 0 →
      ∃ a b : ℝ, HasDerivAt (fun s => u s z) a t ∧ HasDerivAt (uz t) b z ∧ a ≤ b)
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) : u t z ≤ 0 := by
  have hj : ∀ s ∈ Ioo (0:ℝ) 1, u s z ≤ 0 := by
    intro s hs
    by_contra! hpos
    let ε := u s z / 2
    have he : 0 < ε := half_pos hpos
    let v (p : ℝ × ℝ) := u p.1 p.2 - ε * p.1
    have hv : Continuous v := hc.sub (continuous_const.mul continuous_fst)
    obtain ⟨R,hR,hbound⟩ := ((eventually_gt_atTop z).and (htail ε he)).exists
    have hmem : (s,z) ∈ Icc (0:ℝ) s ×ˢ Icc (0:ℝ) R := ⟨⟨hs.1.le,le_rfl⟩,hz,hR.le⟩
    obtain ⟨⟨τ,x⟩,⟨hτ,hx⟩,hmax⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(s,z),hmem⟩ hv.continuousOn
    have hcmp : ε ≤ v (τ,x) := by
      apply le_trans _ (hmax hmem)
      change ε ≤ u s z - ε*s
      have hh := mul_le_of_le_one_right he.le hs.2.le
      unfold ε at *
      linarith
    change ε ≤ u τ x - ε*τ at hcmp
    have hux : ε ≤ u τ x := hcmp.trans (sub_le_self _ (mul_nonneg he.le hτ.1))
    have hτ' : τ ∈ Icc (0:ℝ) 1 := ⟨hτ.1,hτ.2.trans hs.2.le⟩
    have hτ₀ : τ ∈ Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne hτ.1 (fun h => by rw [← h] at hux; linarith [hi x hx.1]),
        hτ.2.trans_lt hs.2⟩
    have hx' : x ∈ Ioo (0:ℝ) R :=
      ⟨lt_of_le_of_ne hx.1 (fun h => by rw [← h] at hux; linarith [hw τ hτ']),
        lt_of_le_of_ne hx.2 (fun h => by rw [h] at hux; exact hbound τ hτ' |>.not_ge hux)⟩
    have hc' : Continuous (u τ) := hc.comp (continuous_const.prodMk continuous_id)
    have hm : IsMaxOn (u τ) (Icc 0 R) x := by
      intro y hy
      have h : v (τ,y) ≤ v (τ,x) := hmax ⟨hτ,hy⟩
      exact (sub_le_sub_iff_right (ε*τ)).mp h
    have h₀ := (hm.isLocalMax (Icc_mem_nhds hx'.1 hx'.2)).hasDerivAt_eq_zero
      (hd τ hτ₀ x hx'.1)
    obtain ⟨a,k,ha,hk,hle⟩ := hp τ hτ₀ x hx'.1 h₀
    have hn := (second_max hx' hm hc' (fun y hy => hd τ hτ₀ y hy.1) hk).2
    have htime : 0 ≤ a - ε * 1 :=
      left_time (f := fun w => u w x - ε*w) hτ₀.1 (fun w hw => hmax (a := (w,x)) (show (w,x) ∈ Icc (0:ℝ) s ×ˢ Icc (0:ℝ) R from
        ⟨⟨hw.1,hw.2.trans hτ.2⟩,hx⟩)) (ha.sub ((hasDerivAt_id' τ).const_mul ε))
    linarith
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    exact hi _ hz
  have ht' : Continuous (fun s => u s z) := hc.comp (continuous_id.prodMk continuous_const)
  apply le_of_tendsto ((ht'.continuousAt (x := t)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio t)))
  filter_upwards [Ioo_mem_nhdsLT h] with s hs using hj s ⟨hs.1,hs.2.trans_le ht.2⟩

/-- Exponentially decaying barriers for an inhomogeneous cell equation. -/
theorem barrier {u uz : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {D B C : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (ha : ∀ t ∈ Ioo (0:ℝ) 1, |a t| ≤ D)
    (hc : Continuous (Function.uncurry u))
    (hi : ∀ z : ℝ, 0 ≤ z → u 0 z ≤ 0)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, u t 0 ≤ B)
    (htail : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z → u t z ≤ C * exp (-z))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z → HasDerivAt (u t) (uz t z) z)
    (hp : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z →
      ∃ d e : ℝ, HasDerivAt (fun s => u s z) d t ∧ HasDerivAt (uz t) e z ∧
        d - e - a t * uz t z ≤ B * exp (-z))
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    u t z ≤ B * exp ((D+2)*t-z) := by
  let v (s y : ℝ) := B * exp ((D+2)*s-y)
  have hv (s y : ℝ) : HasDerivAt (v s) (-v s y) y := by
    simpa [v] using! ((((hasDerivAt_id' y).const_sub ((D+2)*s)).exp).const_mul B)
  have hv' (s y : ℝ) : HasDerivAt (fun τ => v τ y) ((D+2)*v s y) s := by
    have he := (((((hasDerivAt_id' s).const_mul (D+2)).sub_const y).exp).const_mul B)
    unfold v
    convert he using 1
    ring
  have hnv (s y : ℝ) : 0 ≤ v s y := mul_nonneg hB (exp_pos _).le
  have hlow (s y : ℝ) (hs : 0 ≤ s) : B * exp (-y) ≤ v s y :=
    by
      have hy : 0 ≤ (D+2)*s := by positivity
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : -y ≤ (D+2)*s-y)) hB
  apply sub_nonpos.mp
  apply maximum_halfline (u := fun s y => u s y - v s y) (uz := fun s y => uz s y - -v s y)
    _ _ _ _ _ _ ht hz
  · exact hc.sub (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_fst).sub continuous_snd)))
  · exact fun y hy => sub_nonpos.mpr ((hi _ hy).trans (hnv _ _))
  · intro s hs
    have h := hlow s 0 hs.1
    rw [neg_zero,exp_zero,mul_one] at h
    exact sub_nonpos.mpr ((hw s hs).trans h)
  · intro ε hε
    have h : Tendsto (fun y : ℝ => C * exp (-y)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
    filter_upwards [eventually_ge_atTop (0:ℝ),h.eventually (gt_mem_nhds hε)] with y hy hy'
    exact fun s hs => ((sub_le_self _ (hnv s y)).trans (htail s hs y hy)).trans_lt hy'
  · exact fun s hs y hy => (hd s hs y hy).sub (hv s y)
  · intro s hs y hy hm
    obtain ⟨d,e,hd',he,hle⟩ := hp s hs y hy
    have hzz := (hv s y).neg
    rw [neg_neg] at hzz
    refine ⟨_,_,hd'.sub (hv' s y),he.sub hzz,?_⟩
    rw [sub_eq_zero.mp hm] at hle
    linarith [hlow s y hs.1.le,
      mul_le_mul_of_nonneg_right ((neg_le_abs (a s)).trans (ha s hs)) (hnv s y)]

end SingleControl.Pulse
