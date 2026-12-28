module
public import SingleControl.ConeHeatLimit

/-! # Composing instantaneous restrictions -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


/-- Local uniform control near x along a sequence of changes. -/
def LocalLimit (f : ℕ → ℝ → ℝ) (x v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ y : ℝ, |y-x| < η →
    |f i y - v| ≤ ε

theorem LocalLimit.tendsto {f : ℕ → ℝ → ℝ} {x v : ℝ} (h : LocalLimit f x v) :
    Tendsto (fun i => f i x) atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,hh⟩ := h _ (half_pos hε)
  filter_upwards [hh] with i hi
  rw [Real.dist_eq]
  exact (hi x (by simpa using hη)).trans_lt (half_lt_self hε)

namespace Change

variable {f : ℕ → Change} {x v a b M : ℝ}

theorem interior (h : LocalData f atTop x v)
    (hl : Tendsto (fun i => (f i).width) atTop (𝓝 0))
    (hw : ∀ i, (f i).wall 1 = b) (hx : b < x) :
    LocalLimit (fun i => (f i).final) x v := by
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have hp : Tendsto Prod.fst L atTop := tendsto_fst
  have hq : Tendsto Prod.snd L (𝓝 x) := tendsto_snd
  have h' : LocalData (f ∘ Prod.fst) L x v := by
    obtain ⟨A,hA,h⟩ := h
    refine ⟨A,hA,?_⟩
    intro ε hε
    obtain ⟨η,hη,hh⟩ := h _ hε
    exact ⟨η,hη,hp.eventually hh⟩
  let z := fun p : ℕ × ℝ => (p.2 - (f p.1).wall 1)/(f p.1).width
  have hs : ∀ᶠ p in L, (f p.1).wall 1 < p.2 := by
    filter_upwards [hq.eventually_const_lt hx] with p hp
    rwa [hw]
  have hz : ∀ᶠ p in L, 0 ≤ z p :=
    hs.mono fun _ h => div_nonneg (sub_nonneg.mpr h.le) (f _).pos.le
  have ht : Tendsto (fun p => (f p.1).wall 1 + (f p.1).width * z p) L (𝓝 x) := by
    apply hq.congr'
    exact Eventually.of_forall fun p => by simp [z,mul_div_cancel₀ _ (f p.1).pos.ne']
  have ht' : Tendsto (fun p => (f p.1).final p.2) L (𝓝 v) := by
    apply (short_limit h' (hl.comp hp) hz ht).congr'
    filter_upwards [hs] with p h
    exact (ite_eq_left h).symm
  intro ε hε
  obtain ⟨_,hi,_,hy,h⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp ht' ε hε)
  obtain ⟨η,hη,hsub⟩ := Metric.mem_nhds_iff.mp hy
  refine ⟨η,hη,?_⟩
  filter_upwards [hi] with i hi
  intro y hy
  have h' := h hi (hsub (show y ∈ Metric.ball x η by rwa [Metric.mem_ball,Real.dist_eq]))
  rw [Real.dist_eq] at h'
  exact h'.le

theorem exterior (hw : ∀ i, (f i).wall 1 = b) (hx : x < b) :
    LocalLimit (fun i => (f i).final) x 0 := by
  intro ε hε
  refine ⟨b-x,sub_pos.mpr hx,Eventually.of_forall fun i y hy => ?_⟩
  have hn : ¬ (f i).wall 1 < y := by rw [hw]; linarith [(abs_lt.mp hy).2]
  simpa only [final,ite_eq_right hn,sub_zero,abs_zero] using hε.le


/-- The initial trace in the original coordinate, extended by zero. -/
def initial (c : Change) (y : ℝ) : ℝ :=
  if c.wall 0 < y then c.u 0 ((y-c.wall 0)/c.width) else 0

def cut (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) := if max a b < x then g x else 0

/-- Passage through one change between levels, for all x except the
two endpoints. The conclusion can be used for the next change without
any intervening heat interval. -/
theorem cut_local {g : ℝ → ℝ}
    (ha : ∀ i, (f i).wall 0 = a) (hb : ∀ i, (f i).wall 1 = b)
    (hs : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, (f i).wall t ≤ max a b)
    (hl : Tendsto (fun i => (f i).width) atTop (𝓝 0))
    (hM : 0 < M) (hi : ∀ i, ∀ z : ℝ, 0 ≤ z → |(f i).u 0 z| ≤ M)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ Icc (0:ℝ) 1, |(f i).u t 0| ≤ ε)
    (hx : x ≠ a) (hx' : x ≠ b)
    (h : LocalLimit (fun i => (f i).initial) x (g x)) :
    LocalLimit (fun i => (f i).final) x (cut a b g x) := by
  rcases lt_or_gt_of_ne hx' with hxb|hxb
  · rw [cut,ite_eq_right (not_lt.mpr (hxb.le.trans (le_max_right _ _)))]
    exact exterior hb hxb
  apply interior _ hl hb hxb
  let V := cut a b g x
  refine ⟨M+|V|,by positivity,?_⟩
  intro ε hε
  obtain ⟨η,hη,hη'⟩ := h ε hε
  have hx₀ : x ≠ max a b := by
    rcases le_total a b with e|e
    · rwa [max_eq_right e]
    · rwa [max_eq_left e]
  let d := min η (min |x-a| |x-max a b|)
  have hd : 0 < d := lt_min hη
    (lt_min (abs_pos.mpr (sub_ne_zero.mpr hx)) (abs_pos.mpr (sub_ne_zero.mpr hx₀)))
  refine ⟨d,hd,?_⟩
  filter_upwards [hη',hw M hM,hw ε hε] with i hη' hM' hε'
  constructor
  · intro z hz
    refine ⟨(abs_sub _ _).trans (add_le_add (hi i z hz) le_rfl),?_⟩
    intro hy
    rw [ha] at hy
    have hy₁ := (lt_min_iff.mp hy).1
    have hy₂ := (lt_min_iff.mp (lt_min_iff.mp hy).2).1
    have hza := mul_nonneg (f i).pos.le hz
    rcases lt_or_gt_of_ne hx with hxa|hxa
    · rw [abs_of_neg (sub_neg.mpr hxa)] at hy₂
      linarith [(abs_lt.mp hy₂).2]
    · rw [abs_of_pos (sub_pos.mpr hxa)] at hy₂
      have hy' : a < a + (f i).width*z := by linarith [(abs_lt.mp hy₂).1]
      have he := hη' _ hy₁
      simp only [initial,ha i,ite_eq_left hy',add_sub_cancel_left,
        mul_div_cancel_left₀ _ (f i).pos.ne'] at he
      rwa [cut,ite_eq_left (max_lt hxa hxb)]
  · intro t ht
    refine ⟨(abs_sub _ _).trans (add_le_add (hM' t ht) le_rfl),?_⟩
    intro hy
    have hy₁ := (lt_min_iff.mp (lt_min_iff.mp hy).2).2
    have hx' : ¬ max a b < x := by
      intro h'
      rw [abs_of_pos (sub_pos.mpr h')] at hy₁
      linarith [(abs_lt.mp hy₁).1,hs i t ht]
    rw [cut,ite_eq_right hx',sub_zero]
    exact hε' _ ht

/-- The exceptional set of every finite sequence of changes is null. -/
theorem cut_ae {g : ℝ → ℝ}
    (ha : ∀ i, (f i).wall 0 = a) (hb : ∀ i, (f i).wall 1 = b)
    (hs : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, (f i).wall t ≤ max a b)
    (hl : Tendsto (fun i => (f i).width) atTop (𝓝 0))
    (hM : 0 < M) (hi : ∀ i, ∀ z : ℝ, 0 ≤ z → |(f i).u 0 z| ≤ M)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ Icc (0:ℝ) 1, |(f i).u t 0| ≤ ε)
    (h : ∀ᵐ x ∂volume, LocalLimit (fun i => (f i).initial) x (g x)) :
    ∀ᵐ x ∂volume, LocalLimit (fun i => (f i).final) x (cut a b g x) := by
  have hn (y : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ y := by rw [ae_iff]; simp
  filter_upwards [h,hn a,hn b] with x hx h₁ h₂
  exact cut_local ha hb hs hl hM hi hw h₁ h₂ hx


open Transition SingleControl.Pulse

/-- The first ramp in the composable form used by `cut_ae`. -/
theorem first_ae {B : ℕ → ℝ → ℝ} {l : ℕ → ℝ} {d r : ℝ}
    (h : ∀ i, First (B i) a d (l i))
    (c : ∀ i, Cell (B i) r) (hd : 0 < d) (hl : Tendsto l atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, LocalLimit (fun i => ((h i).change (c i)).final) x
      (if 0 < r then W r d x else 0) := by
  let u (i : ℕ) := (h i).change (c i)
  have hw (i : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (u i).wall t = -(r*d)*P t := (h i).location r ht
  have hb (i : ℕ) : (u i).wall 1 = -(r*d) := by rw [hw _ _ (by norm_num),P_one,mul_one]
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ -(r*d) := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hx|hx
  · have hzero : (if 0 < r then W r d x else 0) = 0 := by
      split
      · exact W_empty (by assumption) hd hx.le
      · rfl
    rw [hzero]
    exact exterior hb hx
  · apply interior _ hl hb hx
    have hi (i : ℕ) (z : ℝ) (hz : 0 ≤ z) : (u i).u 0 z = 0 :=
      (h i).start_empty (c i) z hz
    have hu (i : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (u i).u t 0 = ψ t / d :=
      (h i).data (c i) hd t ht
    split
    · rename_i hr
      obtain ⟨M,hM⟩ := W_bounded r d
      have hM' := (abs_nonneg _).trans (hM x)
      refine ⟨M+M+1,by positivity,?_⟩
      intro ε hε
      obtain ⟨η,hη,hη'⟩ := Metric.continuousAt_iff.mp
        ((W_continuous r d).continuousAt (x := x)) ε hε
      simp only [Real.dist_eq] at hη'
      have h' (y : ℝ) : |W r d y - W r d x| ≤ M+M+1 ∧
          (|y-x| < η → |W r d y - W r d x| ≤ ε) :=
        ⟨by linarith [abs_sub (W r d y) (W r d x),hM x,hM y],fun h₁ => (hη' h₁).le⟩
      refine ⟨η,hη,Eventually.of_forall fun i => ?_⟩
      constructor
      · intro z hz
        have hh := h' ((u i).wall 0 + (u i).width*z)
        have hp : 0 ≤ (u i).wall 0 + (u i).width*z := by
          rw [hw _ _ (by norm_num),P_zero,mul_zero,zero_add]
          exact mul_nonneg (u i).pos.le hz
        rw [W_zero hr hd hp] at hh
        rw [hi i z hz]
        exact hh
      · intro t ht
        have hh := h' (-(r*d)*P t)
        rw [W_wall hr hd ht] at hh
        rw [hu i t ht,hw i t ht]
        exact hh
    · rename_i hr
      obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0:ℝ) 1) (smooth.continuous.div_const d).continuousOn
      have hM' : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
      refine ⟨M+1,by positivity,?_⟩
      intro ε hε
      refine ⟨x - -(r*d),sub_pos.mpr hx,Eventually.of_forall fun i => ?_⟩
      constructor
      · intro z hz
        rw [hi i z hz,sub_zero,abs_zero]
        exact ⟨by positivity,fun _ => hε.le⟩
      · intro t ht
        rw [hu i t ht,sub_zero]
        constructor
        · rw [← Real.norm_eq_abs]
          exact (hM _ ht).trans (le_add_of_nonneg_right zero_le_one)
        · intro hy
          have hle : P t ≤ 1 := (forward ⟨t,ht⟩).property.2
          have hrd : 0 ≤ -(r*d) :=
            neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hr) hd.le)
          rw [hw i t ht] at hy
          linarith [(abs_lt.mp hy).1,mul_le_of_le_one_right hrd hle]


end Change
end SingleControl.Cone
