module
public import SingleControl.ChartData
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Derivative errors on a half square -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary.Spatial Set
open scoped ContDiff

variable {p q : Plane → ℝ} {x y R δ : ℝ}

def box (R : ℝ) := Icc (-R) R ×ˢ Icc 0 R

theorem move {f g u v : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (u t) t) (hg : ∀ t : ℝ, HasDerivAt g (v t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |u (x*t) - v (x*t)| ≤ δ) :
    |f x - g x| ≤ |x| * δ + |f 0 - g 0| := by
  have h (t : ℝ) : HasDerivAt (fun t => f (x*t) - g (x*t)) (x * (u (x*t) - v (x*t))) t := by
    have he : HasDerivAt (fun t => x*t) x t := by simpa using! ((hasDerivAt_id' t).const_mul x)
    exact ((hf _).sub (hg _)).scomp t he
  have hc : |(f x - g x) - (f 0 - g 0)| ≤ |x| * δ := by
    have hd (t) (ht : t ∈ Ico (0:ℝ) 1) : ‖x * (u (x*t) - v (x*t))‖ ≤ |x| * δ := by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (hb t (Ico_subset_Icc_self ht)) (abs_nonneg _)
    simpa only [Real.norm_eq_abs,mul_zero,mul_one] using
      norm_image_sub_le_of_norm_deriv_le_segment_01'
        (fun t _ => (h t).hasDerivWithinAt) hd
  have h' := abs_sub_le (f x - g x) (f 0 - g 0) 0
  simp only [sub_zero] at h'
  exact h'.trans (add_le_add_left hc _)

theorem across (hz : (x,y) ∈ box R) (ht : δ ∈ Icc (0:ℝ) 1) :
    (x*δ,y) ∈ box R := by
  refine ⟨abs_le.mp ?_,hz.2⟩
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right (abs_nonneg x) ht.2).trans (abs_le.mpr hz.1)

theorem up (hz : (x,y) ∈ box R) (ht : δ ∈ Icc (0:ℝ) 1) :
    (x,y*δ) ∈ box R :=
  ⟨hz.1,mul_nonneg hz.2.1 ht.1,(mul_le_of_le_one_right hz.2.1 ht.2).trans hz.2.2⟩

theorem estimate (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (h0 : ∀ t, p (t,0) = 0) (h1 : ∀ t, q (t,0) = 0)
    (hd : 0 ≤ δ) (hr : 0 ≤ R)
    (hm : ∀ z ∈ box R, |X (Y p) z - X (Y q) z| ≤ δ)
    (hs : ∀ t ∈ Icc 0 R, |Y p (0,t) - Y q (0,t)| ≤ δ)
    (hz : (x,y) ∈ box R) :
    |p (x,y) - q (x,y)| ≤ R * (R*δ+δ) ∧
    |X p (x,y) - X q (x,y)| ≤ R*δ ∧ |Y p (x,y) - Y q (x,y)| ≤ R*δ+δ := by
  have hv (x y : ℝ) (h : (x,y) ∈ box R) :
      |Y p (x,y) - Y q (x,y)| ≤ R*δ+δ := by
    apply (move (x := x) (fun t => horizontal ((Y_smooth hp).differentiable (by simp) (t,y)))
      (fun t => horizontal ((Y_smooth hq).differentiable (by simp) (t,y)))
      (fun t ht => hm _ (across h ht))).trans
    exact add_le_add (mul_le_mul_of_nonneg_right (abs_le.mpr h.1) hd) (hs _ h.2)
  have hy : |y| ≤ R := by rw [abs_of_nonneg hz.2.1]; exact hz.2.2
  refine ⟨?_,?_,hv x y hz⟩
  · have h := move (x := y) (fun t => vertical (hp.differentiable (by norm_num) (x,t)))
      (fun t => vertical (hq.differentiable (by norm_num) (x,t)))
      (fun t ht => hv _ _ (up hz ht))
    simp only [h0,h1,sub_self,abs_zero,add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hy (by positivity))
  · have h := move (x := y) (δ := δ)
      (fun t => vertical ((X_smooth hp).differentiable (by simp) (x,t)))
      (fun t => vertical ((X_smooth hq).differentiable (by simp) (x,t)))
      (fun t ht => by rw [commute hp,commute hq]; exact hm _ (up hz ht))
    simp only [vanish hp h0,vanish hq h1,sub_self,abs_zero,add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hy hd)

end SingleControl.Chart
