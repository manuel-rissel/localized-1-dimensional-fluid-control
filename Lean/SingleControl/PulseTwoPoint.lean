module
public import SingleControl.PulseParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A two-point maximum principle

A bound for a source term controls the first derivative of its solution.
To avoid differentiating the source we compare simultaneous values at
two different spatial points. This file proves the maximum principle
on the unbounded wedge in these variables.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology Real

private theorem second_interval {f g : ℝ → ℝ} {x L R a : ℝ} (hx : x ∈ Ioo L R)
    (hm : IsMaxOn f (Icc L R) x) (hc : Continuous f)
    (hd : ∀ y ∈ Ioo L R, HasDerivAt f (g y) y) (hdd : HasDerivAt g a x) :
    g x = 0 ∧ a ≤ 0 := by
  let F := fun y => f (y+L)
  let G := fun y => g (y+L)
  have he : x-L+L = x := by ring
  have hm' : IsMaxOn F (Icc 0 (R-L)) (x-L) := by
    intro y hy
    change f (y+L) ≤ f (x-L+L)
    rw [he]
    exact hm ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hd' (y : ℝ) (hy : y ∈ Ioo (0:ℝ) (R-L)) : HasDerivAt F (G y) y := by
    simpa using! (hd (y+L) ⟨by linarith [hy.1],by linarith [hy.2]⟩).comp y
      ((hasDerivAt_id' y).add_const L)
  have hdd' : HasDerivAt G a (x-L) := by
    have ht : HasDerivAt g a (x-L+L) := he.symm ▸ hdd
    simpa using! ht.comp (x-L) ((hasDerivAt_id' (x-L)).add_const L)
  simpa only [G,he] using second_max ⟨sub_pos.mpr hx.1,sub_lt_sub_right hx.2 _⟩ hm'
    (hc.comp (continuous_id.add continuous_const)) hd' hdd'

private def wedge (s R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (Icc 0 s ×ˢ Icc 0 R ×ˢ Icc 0 R) ∩ {p | p.2.2 ≤ p.2.1}

private lemma compact_wedge (s R : ℝ) : IsCompact (wedge s R) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le (continuous_snd.snd) (continuous_snd.fst))

/-- The time derivative at a spatial critical point is bounded above by
the sum of the two second partial derivatives. -/
theorem maximum_wedge {u ux uy : ℝ → ℝ → ℝ → ℝ}
    (hc : Continuous (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2))
    (hi : ∀ x y : ℝ, 0 ≤ y → y ≤ x → u 0 x y ≤ 0)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, 0 ≤ x → u t x 0 ≤ 0)
    (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, 0 ≤ x → u t x x ≤ 0)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc (0:ℝ) 1,
      ∀ y ∈ Icc 0 R, u t R y < ε)
    (hdx : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x y : ℝ, 0 < y → y < x →
      HasDerivAt (fun v => u t v y) (ux t x y) x)
    (hdy : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x y : ℝ, 0 < y → y < x →
      HasDerivAt (u t x) (uy t x y) y)
    (hp : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x y : ℝ, 0 < y → y < x →
      ∃ a b c : ℝ, HasDerivAt (fun s => u s x y) a t ∧
        HasDerivAt (fun v => ux t v y) b x ∧ HasDerivAt (uy t x) c y ∧
        (ux t x y = 0 → uy t x y = 0 → a ≤ b + c))
    {t x y : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) (hyx : y ≤ x) : u t x y ≤ 0 := by
  have hj : ∀ s ∈ Ioo (0:ℝ) 1, u s x y ≤ 0 := by
    intro s hs
    by_contra! hpos
    let ε := u s x y / 2
    have hε : 0 < ε := half_pos hpos
    let v (p : ℝ × ℝ × ℝ) := u p.1 p.2.1 p.2.2 - ε * p.1
    have hv : Continuous v := hc.sub (continuous_const.mul continuous_fst)
    obtain ⟨R,hR,hbound⟩ := ((eventually_gt_atTop x).and (htail ε hε)).exists
    have hm : (s,x,y) ∈ wedge s R :=
      ⟨⟨⟨hs.1.le,le_rfl⟩,⟨hy.trans hyx,hR.le⟩,hy,hyx.trans hR.le⟩,hyx⟩
    obtain ⟨⟨τ,X,Y⟩,⟨⟨hτ,hX,hY⟩,hYX⟩,hmax⟩ :=
      (compact_wedge s R).exists_isMaxOn ⟨(s,x,y),hm⟩ hv.continuousOn
    change Y ≤ X at hYX
    change τ ∈ Icc 0 s at hτ
    change X ∈ Icc 0 R at hX
    change Y ∈ Icc 0 R at hY
    have hcmp : ε ≤ v (τ,X,Y) := by
      apply le_trans _ (hmax hm)
      change ε ≤ u s x y - ε*s
      have hh := mul_le_of_le_one_right hε.le hs.2.le
      unfold ε at *
      linarith
    have hu : ε ≤ u τ X Y := hcmp.trans (sub_le_self _ (mul_nonneg hε.le hτ.1))
    have hτ' : τ ∈ Icc (0:ℝ) 1 := ⟨hτ.1,hτ.2.trans hs.2.le⟩
    have hτ₀ : τ ∈ Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne hτ.1 (fun h => by rw [← h] at hu; linarith [hi X Y hY.1 hYX]),
        hτ.2.trans_lt hs.2⟩
    have hY₀ : 0 < Y :=
      lt_of_le_of_ne hY.1 (fun h => by rw [← h] at hu; linarith [hw τ hτ' X hX.1])
    have hYX' : Y < X :=
      lt_of_le_of_ne hYX (fun h => by rw [h] at hu; linarith [he τ hτ' X hX.1])
    have hXR : X < R :=
      lt_of_le_of_ne hX.2 (fun h => by rw [h] at hu; exact (hbound τ hτ' Y hY).not_ge hu)
    have hmx : IsMaxOn (fun w => u τ w Y) (Icc Y R) X := by
      intro w hw'
      exact (sub_le_sub_iff_right (ε*τ)).mp
        (hmax (a := (τ,w,Y)) ⟨⟨hτ,⟨hY.1.trans hw'.1,hw'.2⟩,hY⟩,hw'.1⟩)
    have hmy : IsMaxOn (u τ X) (Icc 0 X) Y := by
      intro w hw'
      exact (sub_le_sub_iff_right (ε*τ)).mp
        (hmax (a := (τ,X,w)) ⟨⟨hτ,hX,hw'.1,hw'.2.trans hX.2⟩,hw'.2⟩)
    obtain ⟨a,b,c,ha,hb,hc',hle⟩ := hp τ hτ₀ X Y hY₀ hYX'
    obtain ⟨hx₁,hx₂⟩ := second_interval ⟨hYX',hXR⟩ hmx
      (hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun w hw' => hdx τ hτ₀ w Y hY₀ hw'.1) hb
    obtain ⟨hy₁,hy₂⟩ := second_max ⟨hY₀,hYX'⟩ hmy
      (hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (fun w hw' => hdy τ hτ₀ X w hw'.1 hw'.2) hc'
    have htime : 0 ≤ a - ε * 1 :=
      left_time (f := fun w => u w X Y - ε*w) hτ₀.1
        (fun w hw' => hmax (a := (w,X,Y)) ⟨⟨⟨hw'.1,hw'.2.trans hτ.2⟩,hX,hY⟩,hYX⟩)
        (ha.sub ((hasDerivAt_id' τ).const_mul ε))
    linarith [hle hx₁ hy₁]
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    exact hi _ _ hy hyx
  have ht' : Continuous (fun s => u s x y) := hc.comp (continuous_id.prodMk (continuous_const (y := (x,y))))
  apply le_of_tendsto ((ht'.continuousAt (x := t)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio t)))
  filter_upwards [Ioo_mem_nhdsLT h] with s hs using hj s ⟨hs.1,hs.2.trans_le ht.2⟩

end SingleControl.Pulse
