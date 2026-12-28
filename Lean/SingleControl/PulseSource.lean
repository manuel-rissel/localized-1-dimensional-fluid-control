module
public import SingleControl.PulseModulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponentially weighted gradient estimate with a bounded source

No spatial derivative of the source enters the estimate. This permits
iteration on differences of the drift parameter.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology Real Modulus

structure Source (u uz : ℝ → ℝ → ℝ) (a : ℝ → ℝ) (B : ℝ) : Prop where
  nn : 0 ≤ B
  cont : Continuous (Function.uncurry u)
  contZ : Continuous (Function.uncurry uz)
  init : ∀ z : ℝ, 0 ≤ z → u 0 z = 0
  wall : ∀ t ∈ Icc (0:ℝ) 1, u t 0 = 0
  tail : ∃ C, ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z → |u t z| ≤ C * exp (-z)
  space : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z → HasDerivAt (u t) (uz t z) z
  pde : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z →
    ∃ d e : ℝ, HasDerivAt (fun s => u s z) d t ∧ HasDerivAt (uz t) e z ∧
      |d - e - a t * uz t z| ≤ B * exp (-z)

namespace Source
variable {u uz : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {B k : ℝ} (p : Source u uz a B)
variable (hk : 2 ≤ k) (ha : ∀ t ∈ Ioo (0:ℝ) 1, |a t| ≤ k-2)

include p in
lemma neg : Source (fun t z => -u t z) (fun t z => -uz t z) a B where
  nn := p.nn
  cont := p.cont.neg
  contZ := p.contZ.neg
  init z hz := by simp [p.init z hz]
  wall t ht := by simp [p.wall t ht]
  tail := by simpa using p.tail
  space t ht z hz := (p.space t ht z hz).neg
  pde t ht z hz := by
    obtain ⟨d,e,hd,he,h⟩ := p.pde t ht z hz
    refine ⟨_,_,hd.neg,he.neg,?_⟩
    rw [show -d - -e - a t * -uz t z = -(d-e-a t*uz t z) by ring, abs_neg]
    exact h

include p hk ha in
lemma value {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |u t z| ≤ B * exp k * exp (-z) := by
  obtain ⟨C,hC⟩ := p.tail
  have h := abs_barrier (by linarith : 0 ≤ k-2) p.nn ha p.cont p.init
    (fun s hs => by rw [p.wall s hs,abs_zero]; exact p.nn) hC p.space p.pde ht hz
  simpa using h

include p hk ha in
lemma wall_bound {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) :
    u t x ≤ V B k t x 0 := by
  apply sub_nonpos.mp
  apply maximum_halfline (u := fun s z => u s z - V B k s z 0)
    (uz := fun s z => uz s z - X B k s z 0) _ _ _ _ _ _ ht hx
  · exact p.cont.sub (show Continuous (fun w : ℝ × ℝ => V B k w.1 w.2 0) by
      unfold V S Q; fun_prop)
  · intro z hz
    exact sub_nonpos.mpr ((p.init _ hz).le.trans (pos p.nn hk hz))
  · intro s hs
    rw [p.wall s hs,diag,sub_self]
  · intro ε hε
    have h : Tendsto (fun y : ℝ => B * exp k * exp (-y)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (B*exp k)
    filter_upwards [eventually_ge_atTop (0:ℝ),h.eventually (gt_mem_nhds hε)] with y hy hy'
    exact fun s hs => ((sub_le_self _ (pos p.nn hk hy)).trans
      ((le_abs_self _).trans (p.value hk ha hs hy))).trans_lt hy'
  · exact fun s hs z hz => (p.space s hs z hz).sub (dx B k s z 0)
  · intro s hs z hz hm
    obtain ⟨d,e,hd,he,h⟩ := p.pde s hs z hz
    refine ⟨_,_,hd.sub (dt B k s z 0),he.sub (dxx B k s z 0),?_⟩
    rw [sub_eq_zero.mp hm] at h
    linarith [(le_abs_self _).trans h, boundary p.nn hk (ha s hs) hs.1.le hz.le]

include p hk ha in
lemma two_point {t x y : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) (hyx : y ≤ x) :
    u t x - u t y ≤ V B k t x y := by
  have hB := p.nn
  apply sub_nonpos.mp
  apply maximum_wedge (u := fun s z w => u s z - u s w - V B k s z w)
    (ux := fun s z w => uz s z - X B k s z w)
    (uy := fun s z w => -uz s w - Y B k s z w) _ _ _ _ _ _ _ _ ht hy hyx
  · exact ((p.cont.comp (continuous_fst.prodMk continuous_snd.fst)).sub
      (p.cont.comp (continuous_fst.prodMk continuous_snd.snd))).sub
      (show Continuous (fun w : ℝ × ℝ × ℝ => V B k w.1 w.2.1 w.2.2) by
        unfold V S Q; fun_prop)
  · intro z w hw hwz
    rw [p.init z (hw.trans hwz),p.init w hw,sub_zero]
    exact sub_nonpos.mpr (pos hB hk hwz)
  · intro s hs z hz
    rw [p.wall s hs,sub_zero]
    exact sub_nonpos.mpr (p.wall_bound hk ha hs hz)
  · intro s _ z _
    rw [diag,sub_self,sub_self]
  · intro ε hε
    have h : Tendsto (fun z : ℝ => (B*exp k + 2*B*exp k) * exp (-z)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
        (B*exp k + 2*B*exp k)
    filter_upwards [h.eventually (gt_mem_nhds hε)] with z hz
    intro s hs w hw
    have h₁ := (le_abs_self _).trans (p.value hk ha hs (hw.1.trans hw.2))
    have h₃ : Q B k s z w ≤ 2*B * exp k * exp (-z) := by
      rw [Q,mul_assoc (2*B),← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by nlinarith [hs.2,hw.2])) (by positivity)
    have h₅ : -u s w ≤ B * exp (k*s-w) := by
      obtain ⟨C,hC⟩ := p.tail
      have h' := barrier (by linarith : 0 ≤ k-2) hB ha p.neg.cont
        (fun v hv => (p.neg.init v hv).le)
        (fun v hv => by simp [p.wall v hv,hB])
        (fun v hv q hq => (neg_le_abs _).trans (hC v hv q hq))
        p.neg.space (fun v hv q hq => by
          obtain ⟨d,e,hd,he,hle⟩ := p.neg.pde v hv q hq
          exact ⟨d,e,hd,he,(le_abs_self _).trans hle⟩) hs hw.1
      simpa using h'
    unfold V S
    linarith [h₅,mul_nonneg hB (exp_pos (k*s-w)).le]
  · exact fun s hs z w hw hwz => ((p.space s hs z (hw.trans hwz)).sub_const (u s w)).sub (dx B k s z w)
  · exact fun s hs z w hw _ => ((p.space s hs w hw).const_sub (u s z)).sub (dy B k s z w)
  · intro s hs z w hw hwz
    obtain ⟨d,e,hd,he,h⟩ := p.pde s hs z (hw.trans hwz)
    obtain ⟨f,g,hf,hg,h'⟩ := p.pde s hs w hw
    refine ⟨_,_,_,(hd.sub hf).sub (dt B k s z w),he.sub (dxx B k s z w),
      hg.neg.sub (dyy B k s z w),?_⟩
    intro hz₀ hw₀
    rw [sub_eq_zero.mp hz₀] at h
    rw [neg_eq_iff_eq_neg.mp (sub_eq_zero.mp hw₀)] at h'
    linarith [(le_abs_self _).trans h,(neg_le_abs _).trans h',
      source hB hk (ha s hs) hs.1.le hwz.le,
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hwz.le)) hB]

include p hk ha in
private lemma inward {t z : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hz : 0 < z) :
    uz t z ≤ k * (2*B) * exp k * exp (-z) := by
  have h : uz t z ≤ X B k t z z := by
    refine le_of_tendsto_of_tendsto
      (hasDerivAt_iff_tendsto_slope_left_right.mp (p.space t ht z hz)).2
      (hasDerivAt_iff_tendsto_slope_left_right.mp (dx B k t z z)).2 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field,slope_def_field,diag,sub_zero]
    exact div_le_div_of_nonneg_right (p.two_point hk ha (Ioo_subset_Icc_self ht) hz.le
      (le_of_lt hx)) (sub_nonneg.mpr (le_of_lt hx))
  refine h.trans ?_
  rw [X,Q,← mul_assoc,mul_assoc (k*(2*B)),← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [ht.2]))
    (mul_nonneg (by linarith) (mul_nonneg (by norm_num) p.nn))

include p hk ha in
/-- Gradient estimate, including the wall and the two temporal endpoints. -/
theorem gradient {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |uz t z| ≤ k * (2*B) * exp k * exp (-z) := by
  let F := fun w : ℝ × ℝ => k * (2*B) * exp k * exp (-w.2)
  have h : closure (Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) ⊆
      {w : ℝ × ℝ | |uz w.1 w.2| ≤ F w} := by
    apply closure_minimal _ (isClosed_le p.contZ.abs (show Continuous F by unfold F; fun_prop))
    rintro ⟨s,y⟩ ⟨hs,hy⟩
    exact abs_le.mpr ⟨neg_le.mp (p.neg.inward hk ha hs hy),p.inward hk ha hs hy⟩
  rw [closure_prod_eq,closure_Ioo zero_ne_one,closure_Ioi] at h
  exact h (a := (t,z)) ⟨ht,hz⟩

end Source
end SingleControl.Pulse
