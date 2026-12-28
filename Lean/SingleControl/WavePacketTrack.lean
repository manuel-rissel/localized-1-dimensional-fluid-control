module
public import SingleControl.WavePacketWord
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Iteration with a uniform tube for every leg

The comparison path may have a bounded velocity defect. This allows an
explicit quadratic comparison path in the induction on Lie expressions.
-/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word

open Set Filter Metric Real
open scoped Topology ContDiff

variable {S : Set VF} {X : VF} {R L M B T δ ρ h : ℝ}

def Near (X : VF) (R T δ : ℝ) (u : ℝ → E) :=
  ∀ t ∈ Icc (0:ℝ) T, ‖u t‖ ≤ R ∧ ∃ v : E, HasDerivAt u v t ∧ dist v (X (u t)) ≤ δ

theorem travel {u : ℝ → E} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ v, HasDerivAt u v t ∧ ‖v‖ ≤ C) :
    dist (u b) (u a) ≤ C * (b-a) := by
  rw [dist_eq_norm]
  refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := deriv u)
    (fun t ht => (h t ht).choose_spec.1.differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun t ht => ?_) b (right_mem_Icc.mpr hab)
  obtain ⟨v,hv,hb⟩ := h t (Ico_subset_Icc_self ht)
  rwa [hv.deriv]

theorem Near.increment {u : ℝ → E} (hu : Near X R T δ u) {a : ℝ} (ha : 0 ≤ a)
    (hh : 0 ≤ h) (ht : a+h ≤ T)
    (hl : ∀ x : E, ‖x‖ ≤ R+1 → ∀ y : E, ‖y‖ ≤ R+1 → dist (X x) (X y) ≤ L * dist x y)
    (hm : ∀ x : E, ‖x‖ ≤ R → ‖X x‖ ≤ M) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hd : 0 ≤ δ) (hsmall : L * ((δ+M) * h) ≤ δ) :
    dist (u (a+h)) (u a + h • X (u a)) ≤ (2*δ)*h := by
  have hb (t) (ht' : t ∈ Icc a (a+h)) := hu t ⟨ha.trans ht'.1,ht'.2.trans ht⟩
  let f := fun s => u s - (s-a) • X (u a)
  have hb' : ∀ t ∈ Icc a (a+h), ∃ v, HasDerivAt f v t ∧ ‖v‖ ≤ 2*δ := by
    intro t ht'
    have ht₁ : dist (u t) (u a) ≤ (δ+M)*h := by
      refine (travel (C := δ+M) ht'.1 ?_).trans
        (mul_le_mul_of_nonneg_left (by linarith [ht'.2]) (by positivity))
      intro r hr
      obtain ⟨hn,v,hv,he⟩ := hb r ⟨hr.1,hr.2.trans ht'.2⟩
      exact ⟨v,hv,(norm_le_norm_sub_add v (X (u r))).trans
        (add_le_add (by rwa [← dist_eq_norm]) (hm _ hn))⟩
    obtain ⟨hn,v,hv,he⟩ := hb t ht'
    have hdv : HasDerivAt (fun s : ℝ => (s-a) • X (u a)) (X (u a)) t := by
      simpa using (((hasDerivAt_id' t).sub_const a).smul_const (X (u a)))
    refine ⟨_,hv.sub hdv,?_⟩
    rw [← dist_eq_norm]
    have h₀ := (hb a (left_mem_Icc.mpr (le_add_of_nonneg_right hh))).1
    have hx := hl (u t) (by linarith) (u a) (by linarith)
    rw [two_mul]
    exact (dist_triangle _ (X (u t)) _).trans (add_le_add he
      (hx.trans ((mul_le_mul_of_nonneg_left ht₁ hL).trans hsmall)))
  have hv := travel (le_add_of_nonneg_right hh) hb'
  simp only [f,add_sub_cancel_left, sub_self,zero_smul,sub_zero] at hv
  rw [dist_eq_norm,add_comm (u a),← sub_sub,← dist_eq_norm]
  exact hv

def allowance (L h δ : ℝ) (i : ℕ) := i*h*(3*δ)*exp (i*h*L)

theorem allowance_next (hL : 0 ≤ L) (hh : 0 ≤ h) (hd : 0 ≤ δ) (i : ℕ) :
    (1+h*L) * allowance L h δ i + 3*δ*h ≤ allowance L h δ (i+1) := by
  have h₁ : 1 + h*L ≤ exp (h*L) := by linarith [Real.add_one_le_exp (h*L)]
  have h₂ : 1 ≤ exp (((i:ℝ)+1)*h*L) := Real.one_le_exp_iff.mpr (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ allowance L h δ i by unfold allowance; positivity))
    (le_mul_of_one_le_right (show 0 ≤ 3*δ*h by positivity) h₂)).trans_eq ?_
  unfold allowance
  rw [Nat.cast_succ,show ((i:ℝ)+1)*h*L = h*L + i*h*L by ring,Real.exp_add]
  ring

theorem mesh_track (hT : 0 < T) (ht : T ≤ B)
    (hd : 0 < δ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hl : ∀ x : E, ‖x‖ ≤ R+1 → ∀ y : E, ‖y‖ ≤ R+1 → dist (X x) (X y) ≤ L * dist x y)
    (hm : ∀ x : E, ‖x‖ ≤ R → ‖X x‖ ≤ M)
    (hb : 3 * exp (B*L) * δ * T < min ρ 1)
    {n : ℕ} (hh : 0 < h) (hn : (n:ℝ)*h = T) (hsmall : L * ((δ+M) * h) ≤ δ)
    {η : ℝ} (hη : η ≤ δ) (hρ : η + 3 * exp (B*L) * δ * T ≤ ρ)
    {W : Script} (hw : ∀ x : E, ‖x‖ ≤ R+1 → ∃ y : E,
      Run S (ball x η) W x y ∧ dist y (x + h • X x) ≤ η*h)
    {u : ℝ → E} (hu : Near X R T δ u) :
    ∃ p : ℕ → E, p 0 = u 0 ∧
      (∀ i ≤ n, dist (p i) (u (i*h)) ≤ 3 * exp (B*L) * δ * T) ∧
      ∀ i < n, Run S (ball (u (i*h)) ρ) W (p i) (p (i+1)) := by
  have hf : ∀ x : E, ∃ y : E, ‖x‖ ≤ R+1 →
      Run S (ball x η) W x y ∧ dist y (x + h • X x) ≤ η*h := by
    intro x
    by_cases hx : ‖x‖ ≤ R+1
    · obtain ⟨y,hy⟩ := hw x hx
      exact ⟨y,fun _ => hy⟩
    · exact ⟨x,fun h => (hx h).elim⟩
  choose F hF using hf
  let p (i : ℕ) := F^[i] (u 0)
  have hp (i : ℕ) : p (i+1) = F (p i) := Function.iterate_succ_apply' _ _ _
  have htime (i : ℕ) (hi : i ≤ n) : (i:ℝ)*h ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ n) hh.le).trans_eq hn
  have hbound (i : ℕ) (hi : i ≤ n) : allowance L h δ i ≤ 3 * exp (B*L) * δ * T := by
    unfold allowance
    rw [show 3 * exp (B*L) * δ * T = T * (3*δ) * exp (B*L) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (htime i hi) (by positivity))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((htime i hi).trans ht) hL))
      (exp_pos _).le (by positivity)
  have inside (i : ℕ) (hi : i ≤ n) (he : dist (p i) (u (i*h)) ≤ allowance L h δ i) :
      ‖p i‖ ≤ R+1 ∧ ‖u (i*h)‖ ≤ R+1 := by
    have hr := (hu (i*h) ⟨by positivity,htime i hi⟩).1
    have hd' := (he.trans (hbound i hi)).trans (hb.le.trans (min_le_right _ _))
    rw [dist_eq_norm] at hd'
    exact ⟨by linarith [norm_le_norm_sub_add (p i) (u (i*h))],by linarith⟩
  have hclose (i : ℕ) (hi : i ≤ n) : dist (p i) (u (i*h)) ≤ allowance L h δ i := by
    induction i with
    | zero => simp [p,allowance]
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      have e := ih hi'
      obtain ⟨hx,hy⟩ := inside i hi' e
      have hi₁ : (i:ℝ)*h+h ≤ T := by simpa [Nat.cast_succ,add_mul] using htime _ hi
      have hy' := hu.increment (a := i*h) (by positivity) hh.le hi₁ hl hm hL hM hd.le hsmall
      have hx' := (hF _ hx).2
      have hd₁ := (dist_add_add_le (p i) (h • X (p i)) (u (i*h)) (h • X (u (i*h))))
      rw [dist_eq_norm (h • X (p i)),← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hh,← dist_eq_norm] at hd₁
      have hd₂ := (hl _ hx _ hy).trans (mul_le_mul_of_nonneg_left e hL)
      have hd₃ := hd₁.trans (add_le_add e (mul_le_mul_of_nonneg_left hd₂ hh.le))
      rw [hp,Nat.cast_succ,add_mul,one_mul]
      refine (dist_triangle4 _ (p i + h • X (p i)) (u (i*h) + h • X (u (i*h))) _).trans ?_
      rw [dist_comm _ (u (i*h+h))]
      apply le_trans _ (allowance_next hL hh.le hd.le i)
      linarith only [hx',hy',hd₃,mul_le_mul_of_nonneg_right hη hh.le]
  refine ⟨p,rfl,fun i hi => (hclose i hi).trans (hbound i hi),?_⟩
  intro i hi
  rw [hp]
  apply (hF _ (inside i hi.le (hclose i hi.le)).1).1.mono
  intro x hx
  rw [mem_ball] at hx ⊢
  exact (dist_triangle _ (p i) _).trans_lt ((add_lt_add_of_lt_of_le hx
    ((hclose i hi.le).trans (hbound i hi.le))).trans_le hρ)

/-- A single repeated word, with the intermediate points and the entire
path of every leg controlled at the corresponding subdivision time. -/
theorem step_mesh (hx : ContDiff ℝ ∞ X) (hs : Step S X) (R B : ℝ)
    (hR : 0 < R) (_hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ T δ ρ : ℝ, 0 < T → T ≤ B → 0 < δ → 0 < ρ →
      C * δ * T < min ρ 1 → ∀ᶠ n : ℕ in atTop, ∃ W : Script,
        ∀ u, Near X R T δ u → ∃ p : ℕ → E, p 0 = u 0 ∧
          (∀ i ≤ n, dist (p i) (u (i*(T/n))) ≤ C * δ * T) ∧
          ∀ i < n, Run S (ball (u (i*(T/n))) ρ) W (p i) (p (i+1)) := by
  obtain ⟨L,hL⟩ := hx.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:E) (R+1)) (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn
    hx.continuous.continuousOn
  have hm : ∀ x : E, ‖x‖ ≤ R → ‖X x‖ ≤ M :=
    fun x ht => hM x (by simpa [Metric.mem_closedBall])
  have hl : ∀ x : E, ‖x‖ ≤ R+1 → ∀ y : E, ‖y‖ ≤ R+1 →
      dist (X x) (X y) ≤ (L:ℝ) * dist x y := by
    intro x h₁ y h₂
    exact hL.dist_le_mul x (by simpa [Metric.mem_closedBall]) y (by simpa [Metric.mem_closedBall])
  refine ⟨3 * exp (B*L),by positivity,?_⟩
  intro T δ ρ hT ht hd _ hb
  let η := min δ (ρ - 3 * exp (B*L) * δ * T)
  have he : 0 < η := lt_min hd (sub_pos.mpr (lt_min_iff.mp hb).1)
  have ht₀ : Tendsto (fun n : ℕ => T / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => T / (n:ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht₀, by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact show 0 < T / (n:ℝ) by positivity⟩
  have hs' : Tendsto (fun n : ℕ => (L:ℝ) * ((δ+M)*(T/n))) atTop (𝓝 0) := by
    simpa using (ht₀.const_mul (δ+M)).const_mul (L:ℝ)
  filter_upwards [ht'.eventually (hs (R+1) (by positivity) η he),
    hs'.eventually (gt_mem_nhds hd),eventually_gt_atTop 0] with n hn hsmall hn'
  obtain ⟨W,hW⟩ := hn
  refine ⟨W,fun u hu => mesh_track hT ht hd L.coe_nonneg
    ((norm_nonneg _).trans (hm 0 (by simpa using hR.le))) hl hm hb (n := n)
    (by positivity) (mul_div_cancel₀ T (by positivity)) hsmall.le (min_le_left _ _)
    (le_sub_iff_add_le.mp (min_le_right _ _)) hW hu⟩

def repeatWord (W : Script) : ℕ → Script
  | 0 => []
  | n+1 => repeatWord W n ++ W

theorem step_track (hx : ContDiff ℝ ∞ X) (hs : Step S X) (R B : ℝ)
    (hR : 0 < R) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ T δ ρ : ℝ, 0 < T → T ≤ B → 0 < δ → 0 < ρ →
      C * δ * T < min ρ 1 → ∃ W : Script, ∀ u : ℝ → E,
        (∀ t ∈ Icc (0:ℝ) T, ‖u t‖ ≤ R ∧ ∃ v : E,
          HasDerivAt u v t ∧ dist v (X (u t)) ≤ δ) →
        ∃ y : E, Run S (⋃ t ∈ Icc (0:ℝ) T, ball (u t) ρ) W (u 0) y ∧
          dist y (u T) ≤ C * δ * T := by
  obtain ⟨C,hC,hm⟩ := step_mesh hx hs R B hR hB
  refine ⟨C,hC,?_⟩
  intro T δ ρ hT ht hd hr hb
  obtain ⟨n,⟨W,hW⟩,hn⟩ := ((hm T δ ρ hT ht hd hr hb).and (eventually_gt_atTop 0)).exists
  refine ⟨repeatWord W n,?_⟩
  intro u hu
  obtain ⟨p,hp,he,hw⟩ := hW u hu
  have hn' : (n:ℝ)*(T/n) = T := mul_div_cancel₀ T (by positivity)
  refine ⟨p n,?_,by simpa only [hn'] using he n le_rfl⟩
  suffices ∀ i ≤ n, Run S (⋃ t ∈ Icc (0:ℝ) T, ball (u t) ρ)
      (repeatWord W i) (u 0) (p i) from this n le_rfl
  intro i hi
  induction i with
  | zero =>
    rw [hp]
    exact .nil (mem_iUnion₂.mpr ⟨0,left_mem_Icc.mpr hT.le,mem_ball_self hr⟩)
  | succ i ih =>
    have htt : (i:ℝ)*(T/n) ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le hi : (i:ℝ) ≤ n)
        (by positivity : 0 ≤ T / (n:ℝ))).trans_eq hn'
    exact (ih (Nat.le_of_succ_le hi)).append ((hw i hi).mono
      (fun _ hx => mem_iUnion₂.mpr ⟨_,⟨by positivity,htt⟩,hx⟩))

end SingleControl.WavePacket.Word
