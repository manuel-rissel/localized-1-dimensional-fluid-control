module
public import SingleControl.ConeKernel
public import SingleControl.ConeFirst

/-! # Free heat and uniqueness on stationary time slots -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace Kernel

variable {f : ℝ → ℝ} {t x M : ℝ}

/-- Gaussian convolution in a representation continuous at initial time. -/
def response (f : ℝ → ℝ) (t x : ℝ) := ∫ y, density y * f (x+radius t*y)

theorem response_zero (f : ℝ → ℝ) (x : ℝ) : response f 0 x = f x := by
  simp only [response,radius,mul_zero,sqrt_zero,zero_mul,add_zero,integral_mul_const,
    density_mass,one_mul]

theorem response_eq (f : ℝ → ℝ) (ht : 0 < t) (x : ℝ) :
    response f t x = convolve f t x := by
  let g (y : ℝ) := f y * K t (x-y)
  have hp := radius_pos ht
  have h := Measure.integral_comp_mul_left (fun y => g (x+y)) (radius t)
  rw [integral_add_left_eq_self,abs_of_pos (inv_pos.mpr hp),smul_eq_mul] at h
  have hh : convolve f t x = radius t * ∫ y, g (x+radius t*y) := by
    rw [h,mul_inv_cancel_left₀ hp.ne']
    rfl
  rw [hh,← integral_const_mul,response]
  apply integral_congr_ae
  filter_upwards with y
  have harg : (x-(x+radius t*y))/radius t = -y := by
    rw [sub_add_cancel_left,neg_div,mul_div_cancel_left₀ _ hp.ne']
  have he : density (-y) = density y := by simp [density]
  dsimp [g,K]
  rw [harg,he]
  field_simp

theorem response_bound (hb : ∀ x, |f x| ≤ M) (t x : ℝ) :
    |response f t x| ≤ M := by
  have h : (∫ y, density y * M) = M := by rw [integral_mul_const,density_mass,one_mul]
  rw [← Real.norm_eq_abs,← h,response]
  apply norm_integral_le_of_norm_le (density_integrable.mul_const _)
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (density_pos y)]
  exact mul_le_mul_of_nonneg_left (hb _) (density_pos _).le

theorem response_continuous (hc : Continuous f) (hb : ∀ x, |f x| ≤ M) :
    Continuous (Function.uncurry (response f)) := by
  have hr : Continuous radius := by unfold radius; fun_prop
  refine continuous_of_dominated (F := fun p : ℝ × ℝ => fun y =>
    density y * f (p.2 + radius p.1*y)) ?_ ?_ (density_integrable.mul_const M) ?_
  · exact fun p => (density_continuous.mul
      (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · intro p
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (density_pos y)]
    exact mul_le_mul_of_nonneg_left (hb _) (density_pos _).le
  · filter_upwards with y
    exact continuous_const.mul (hc.comp
      (continuous_snd.add ((hr.comp continuous_fst).mul continuous_const)))

theorem response_odd (ho : ∀ y, f (-y) = -f y) (t : ℝ) :
    response f t 0 = 0 := by
  let g (y : ℝ) := density y * f (radius t * y)
  have hg : (fun y => g (-y)) = fun y => -g y := by funext y; simp [g,mul_neg,ho,density]
  have h := integral_neg_eq_self g volume
  rw [hg,integral_neg] at h
  have h' : (∫ y, g y) = 0 := by linarith
  simpa only [response,g,zero_add] using h'

theorem response_space (hf : Integrable f) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (response f t) (gradient f t x) x := by
  rw [show response f t = convolve f t by funext y; exact response_eq _ ht _]
  exact convolve_space hf _ _

theorem response_time (hf : Integrable f) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun u => response f u x) (laplace f t x) t := by
  apply (convolve_time hf ht x).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact response_eq _ hu _


/-- Difference between a rescaled solution on a stationary slot and the
Gaussian evolution of the odd extension of its initial value. -/
def difference (c : Change) (h : ∀ t ∈ Ioo (0:ℝ) 1, c.drift t = 0)
    (hc : Continuous f) (hf : Integrable f) (hb : ∀ x, |f x| ≤ M) : Change where
  width := c.width
  pos := c.pos
  wall := fun _ => 0
  drift := fun _ => 0
  wc := continuous_const
  dw := fun t _ => by simpa using hasDerivAt_const t (0:ℝ)
  u t z := c.u t z - response f (c.width^2*t) (c.width*z)
  uz t z := c.uz t z - gradient f (c.width^2*t) (c.width*z)*c.width
  cont := c.cont.sub ((response_continuous hc hb).comp (show Continuous
    (fun p : ℝ × ℝ => (c.width^2*p.1,c.width*p.2)) by fun_prop))
  bound := by
    obtain ⟨A,hA⟩ := c.bound
    exact ⟨A+M,fun t ht z hz => (abs_sub _ _).trans
      (add_le_add (hA _ ht _ hz) (response_bound hb _ _))⟩
  space := by
    intro t ht z hz
    have h₁ := mul_pos (sq_pos_of_pos c.pos) ht.1
    simpa only [mul_one] using! (c.space _ ht z hz).sub
      ((response_space hf h₁ _).comp z ((hasDerivAt_id' z).const_mul c.width))
  heat := by
    intro t ht z hz
    obtain ⟨a,ha,ha'⟩ := c.heat _ ht _ hz
    rw [h t ht,zero_mul,sub_zero] at ha'
    have h₁ := mul_pos (sq_pos_of_pos c.pos) ht.1
    have hd := ha.sub ((response_time hf h₁ (c.width*z)).comp t
      ((hasDerivAt_id' t).const_mul (c.width^2)))
    have he := ha'.sub (((gradient_space hf (c.width^2*t) _).comp z
      ((hasDerivAt_id' z).const_mul c.width)).mul_const c.width)
    refine ⟨_,hd,?_⟩
    convert! he using 1
    ring

theorem stationary (c : Change) (h : ∀ t ∈ Ioo (0:ℝ) 1, c.drift t = 0)
    (hc : Continuous f) (hf : Integrable f) (hb : ∀ x, |f x| ≤ M)
    (ho : ∀ y, f (-y) = -f y)
    (hi : ∀ z : ℝ, 0 ≤ z → c.u 0 z = f (c.width*z))
    (hw : ∀ t ∈ Icc (0:ℝ) 1, c.u t 0 = 0)
    (z : ℝ) (hz : 0 ≤ z) :
    c.u 1 z = response f (c.width^2) (c.width*z) := by
  let d := difference c h hc hf hb
  have h₀ (y : ℝ) (hy : 0 ≤ y) : d.u 0 y = 0 := by
    simp only [d,difference,mul_zero,response_zero,hi y hy,sub_self]
  have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : d.u t 0 = 0 := by
    simp only [d,difference,mul_zero,hw t ht,response_odd ho,sub_self]
  simpa only [d,difference,mul_one,sub_eq_zero] using d.zero h₀ h₁ hz


def odd (f : ℝ → ℝ) (y : ℝ) := if 0 ≤ y then f y else -f (-y)

theorem odd_of_nonneg (f : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y) : odd f y = f y :=
  ite_eq_left hy

theorem odd_neg (h0 : f 0 = 0) (y : ℝ) : odd f (-y) = -odd f y := by
  rcases lt_trichotomy y 0 with h|h|h
  · simp [odd,neg_nonneg.mpr h.le,h.not_ge]
  · simp [odd,h,h0]
  · simp [odd,h.le,(neg_neg_of_pos h).not_ge]

theorem odd_continuous (hc : Continuous f) (h0 : f 0 = 0) : Continuous (odd f) := by
  apply continuous_if_le continuous_const continuous_id hc.continuousOn
    (hc.comp continuous_neg).neg.continuousOn
  intro x hx
  change 0 = x at hx
  simp [← hx,h0]

theorem integrable_decay : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ))]
  apply IntegrableOn.union
  · exact (integrableOn_exp_Iic 0).congr_fun
      (fun x hx => by simp [abs_of_nonpos hx.out]) measurableSet_Iic
  · exact (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun x hx => by simp [abs_of_pos hx.out]) measurableSet_Ioi

theorem odd_decay (hd : ∀ y : ℝ, 0 ≤ y → |f y| ≤ M * exp (-y)) (y : ℝ) :
    |odd f y| ≤ M * exp (-|y|) := by
  by_cases hy : 0 ≤ y
  · rw [odd_of_nonneg _ hy,abs_of_nonneg hy]
    exact hd _ hy
  · rw [odd,ite_eq_right hy,abs_neg,abs_of_neg (not_le.mp hy)]
    exact hd _ (neg_nonneg.mpr (not_le.mp hy).le)

theorem odd_integrable (hc : Continuous f) (h0 : f 0 = 0)
    (hd : ∀ y : ℝ, 0 ≤ y → |f y| ≤ M * exp (-y)) :
    Integrable (odd f) := by
  apply (integrable_decay.const_mul M).mono' (odd_continuous hc h0).aestronglyMeasurable
  exact Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact odd_decay hd y

open SingleControl.Pulse

/-- The actual cell on a stationary time slot is the heat evolution of
the odd extension of the data at the start of the slot. -/
theorem stationary_cell {b : ℝ → ℝ} {r a l : ℝ} (c : Cell b r) (hb : Shape b)
    (m : ℝ) (ha : 0 ≤ a) (hl : 0 < l) (he : a+l^2 ≤ 1)
    (hw : ∀ t ∈ Icc a (a+l^2), b t = 0) (z : ℝ) (hz : 0 ≤ z) :
    m * c.H (a+l^2) z = response (odd (fun y => m * c.H a y)) (l^2) z := by
  let f := fun y => m * c.H a y
  let d := Change.ofCell c hb m ha hl he
  have h₀ : a ∈ Icc (0:ℝ) 1 := ⟨ha,(le_add_of_nonneg_right (sq_nonneg _)).trans he⟩
  have hf : Continuous f := continuous_const.mul (c.H_cont a)
  have hf₀ : f 0 = 0 := by
    rw [show f 0 = m * c.H a 0 from rfl,c.wall _ h₀,hw a
      (left_mem_Icc.mpr (le_add_of_nonneg_right (sq_nonneg _))),mul_zero]
  have hdec (y : ℝ) (hy : 0 ≤ y) : |f y| ≤ |m| * c.C * exp (-y) := by
    rw [show f y = m * c.H a y from rfl,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (c.decay a h₀ y hy).1 (abs_nonneg _)
  have hbd (y : ℝ) : |odd f y| ≤ |m| * c.C :=
    (odd_decay hdec _).trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) c.nonneg)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))
  have hwall (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : b (a+l^2*s) = 0 := by
    exact hw _ ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hs.1),
      add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) hs.2)⟩
  have hd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : d.drift s = 0 := by
    simp [d,Change.ofCell,hwall s (Ioo_subset_Icc_self hs)]
  have hi (y : ℝ) (hy : 0 ≤ y) : d.u 0 y = odd f (d.width*y) := by
    rw [odd_of_nonneg f (mul_nonneg d.pos.le hy)]
    simp only [d,Change.ofCell,mul_zero,add_zero,f]
  have hw' (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : d.u s 0 = 0 := by
    simp only [d,Change.ofCell,mul_zero,c.wall _ (Change.time_closed ha he hs),hwall _ hs]
  have h := stationary d hd (odd_continuous hf hf₀) (odd_integrable hf hf₀ hdec)
    hbd (odd_neg hf₀) hi hw' _ (div_nonneg hz hl.le)
  simpa only [d,Change.ofCell,mul_one,mul_div_cancel₀ _ hl.ne',f] using h


end Kernel
end SingleControl.Cone
