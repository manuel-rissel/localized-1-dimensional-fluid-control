module
public import SingleControl.WavePacketRealize
public import SingleControl.WavePacketShrink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shared scripts for target paths with positive wall clearance -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word

open Filter Set Metric
open scoped ContDiff Topology

variable {U K V : Set ℝ} {X : VF} {J : Type} [Fintype J] {w : J → ℝ → ℝ}
    {H : Ham} {B T ε κ : ℝ}

theorem elementary_mono (hv : V ⊆ U) : elementary V ⊆ elementary U := by
  rintro X ⟨n,hn,sine,a,rfl⟩
  exact ⟨n,hn,sine,⟨a.toFun,a.smooth,a.compact,a.inside.trans hv⟩,rfl⟩

theorem Run.widen {C : Set E} {W : Script} {x y : E}
    (h : Run (elementary V) C W x y) (hv : V ⊆ U) : Run (elementary U) C W x y := by
  induction h with
  | nil hx => exact .nil hx
  | leg hX a u hu hc => exact .leg (elementary_mono hv hX) a u hu hc
  | append _ _ ih ik => exact ih.append ik

theorem Realizes.widen (h : Realizes (elementary V) X) (hv : V ⊆ U) :
    Realizes (elementary U) X := by
  intro a R hR δ hd
  filter_upwards [h a R hR δ hd] with s hs
  obtain ⟨W,hW⟩ := hs
  refine ⟨W,fun x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := hW x hx
  exact ⟨y,hy.widen hv,he⟩

/-- It is enough to decide ties on the compact set itself. The smooth
multiplier b is defined on the entire parameter plane. -/
theorem selected_field (i₀ : J) (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hn : ∀ t ∈ K, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) K ∨ ∀ t ∈ K, w i t ≠ w i₀ t)
    (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    {R : ℝ} (hr : 0 < R) (hz : ∀ x D, R ≤ D → H x D = 0) :
    ∃ b : ℝ × ℝ → ℝ, ContDiff ℝ ∞ b ∧ Realizes (elementary U) (target b H) ∧
      ∀ i, ∀ t ∈ K, b (w i t,t) = if w i t = w i₀ t then 1 else 0 := by
  obtain ⟨V,v,hv,hk',hv',heq,hw',hn',he'⟩ := extend_ties i₀ hu hs hw hn he
  obtain ⟨χ,ρ,a,hχ,_,hρ,ha⟩ := smooth_selector i₀ hv hk hk' hw' hn' he'
  refine ⟨_,level_smooth (Fintype.card J) a,
    (realizes_target _ a ρ hρ h hp hr hz).widen hv',?_⟩
  intro i t ht
  have h₁ := ha i t
  rw [heq i ht,heq i₀ ht,hχ t ht] at h₁
  exact h₁

theorem weight_bound (hk : IsCompact K) (hs : K ⊆ U) (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) :
    ∃ A : ℝ, ∀ i, ∀ t ∈ K, ‖(w i t,t)‖ ≤ A := by
  let C := ⋃ i, (fun t => (w i t,t)) '' K
  have hc : IsCompact C := isCompact_iUnion fun i =>
    hk.image_of_continuousOn (((hw i).continuousOn.mono hs).prodMk continuousOn_id)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (continuous_id.continuousOn)
  exact ⟨A,fun i t ht => hA _ (mem_iUnion.mpr ⟨i,t,ht,rfl⟩)⟩

/-- The ball condition is checked along the full elementary trajectories.
For each clock interval it compares to every target point in the interval. -/
def tube (u : ℝ → ℝ × ℝ) (a b ε κ : ℝ) : Set E :=
  {y | κ/2 < y.2.2 ∧ ∀ t ∈ Icc a b, dist y.2 (u t) < ε}

def Follows (U : Set ℝ) (b : Param) (W : Script) (T ε κ : ℝ) (n : ℕ)
    (u : ℝ → ℝ × ℝ) : Prop :=
  ∃ p : ℕ → ℝ × ℝ, p 0 = u 0 ∧ dist (p n) (u T) < ε ∧
    ∀ i < n, Run (elementary U) (tube u (i*(T/n)) ((i+1:ℕ)*(T/n)) ε κ)
      W (b,p i) (b,p (i+1))

theorem follows_of_mesh {u : ℝ → ℝ × ℝ} {b : Param} {W : Script} {n : ℕ}
    {h ρ A : ℝ} (hn : (n:ℝ) * h = T) (hh : 0 < h) (ht : h = T/n)
    (hρ : ρ ≤ min (ε/2) (κ/2)) (he : 0 < ε)
    (hc : ∀ s ∈ Icc (0:ℝ) T, κ ≤ (u s).2)
    (hv : ∀ t ∈ Icc (0:ℝ) T, ∃ v, HasDerivAt u v t ∧ ‖v‖ ≤ A)
    (ha : 0 ≤ A) (hsmall : A*h ≤ ε/2)
    {p : ℕ → E} (h₀ : p 0 = (b,u 0))
    (hb : ∀ i ≤ n, dist (p i) (b,u (i*h)) < ρ)
    (hw : ∀ i < n, Run (elementary U) (ball (b,u (i*h)) ρ) W (p i) (p (i+1))) :
    Follows U b W T ε κ n u := by
  have hf (i : ℕ) (hi : i ≤ n) : (p i).1 = b := by
    induction i with
    | zero => rw [h₀]
    | succ i ih => exact (hw i hi).frozen.trans (ih (Nat.le_of_succ_le hi))
  have hε := hρ.trans (min_le_left _ _)
  have hκ := hρ.trans (min_le_right _ _)
  refine ⟨fun i => (p i).2,congrArg Prod.snd h₀,?_,?_⟩
  · have h := hb n le_rfl
    rw [hn,Prod.dist_eq] at h
    exact ((max_lt_iff.mp h).2.trans_le hε).trans (half_lt_self he)
  intro i hi
  rw [← ht,← hf i hi.le]
  have hy : (p i).1 = (p (i+1)).1 := (hw i hi).frozen.symm
  change Run _ _ W (p i) ((p i).1,(p (i+1)).2)
  rw [hy]
  apply (hw i hi).mono
  intro y hy'
  have hd := mem_ball.mp hy'
  rw [Prod.dist_eq] at hd
  have hd' : dist y.2 (u (i*h)) < ρ := (max_lt_iff.mp hd).2
  have ht' : (i:ℝ)*h+h ≤ T := by
    have h' := (mul_le_mul_of_nonneg_right (by exact_mod_cast hi :
      ((i+1:ℕ):ℝ) ≤ n) hh.le).trans_eq hn
    simpa [Nat.cast_succ,add_mul] using h'
  constructor
  · have h' := hd'
    rw [Prod.dist_eq] at h'
    have hd₁ := (max_lt_iff.mp h').2
    rw [Real.dist_eq, abs_lt] at hd₁
    linarith [hc (i*h) ⟨by positivity,by linarith⟩]
  intro s hs
  rw [Nat.cast_succ,add_mul,one_mul] at hs
  have hv' := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le
    (f := u) (fun t ht => (hv t ht).choose_spec.1.differentiableAt)
    (fun t ht => by obtain ⟨v,hv,hb⟩ := hv t ht; rwa [hv.deriv])
    (show (i:ℝ)*h ∈ Icc (0:ℝ) T from ⟨by positivity,by linarith⟩)
    (show s ∈ Icc (0:ℝ) T from ⟨le_trans (by positivity) hs.1,hs.2.trans ht'⟩)
  rw [← dist_eq_norm,dist_comm,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.1)] at hv'
  have hd₂ := hv'.trans ((mul_le_mul_of_nonneg_left (show s-i*h ≤ h by
    linarith [hs.2]) ha).trans hsmall)
  exact (dist_triangle _ (u (i*h)) _).trans_lt ((add_lt_add_of_lt_of_le
    (hd'.trans_le hε) hd₂).trans_eq (add_halves ε))

theorem follow_lift (hs : ContDiff ℝ ∞ X) (hx : Step (elementary U) X)
    (hB : 0 < B) (ht : 0 < T) (he : 0 < ε) (hk : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∃ W : Script, ∀ b : Param, ∀ u : ℝ → ℝ × ℝ,
      (∀ t ∈ Icc (0:ℝ) T, ‖(b,u t)‖ ≤ B ∧ κ ≤ (u t).2 ∧
        HasDerivAt (fun s => (b,u s)) (X (b,u t)) t) → Follows U b W T ε κ n u := by
  obtain ⟨C,hC,hm⟩ := step_mesh hs hx B T hB ht
  let ρ := min (ε/2) (κ/2)
  have hr : 0 < ρ := lt_min (half_pos he) (half_pos hk)
  let δ := (min ρ 1 / 2) / (C*T)
  have hd : 0 < δ := by unfold δ; positivity
  have hb : C*δ*T < min ρ 1 := by
    rw [mul_right_comm]; unfold δ; rw [mul_div_cancel₀ _ (by positivity : C*T ≠ 0)]
    exact half_lt_self (lt_min hr zero_lt_one)
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:E) B).exists_bound_of_continuousOn
    hs.continuous.continuousOn
  have ha := (norm_nonneg _).trans (hA 0 (mem_closedBall_self hB.le))
  have ht₀ : Tendsto (fun n : ℕ => T / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => A * (T / (n:ℝ))) atTop (𝓝 0) := by
    simpa using ht₀.const_mul A
  filter_upwards [hm T δ ρ ht le_rfl hd hr hb,eventually_gt_atTop 0,
    ht'.eventually (gt_mem_nhds (half_pos he))] with n hn hn' hsmall
  obtain ⟨W,hW⟩ := hn
  refine ⟨W,fun b u hu => ?_⟩
  obtain ⟨p,hp,he',hw⟩ := hW (fun t => (b,u t)) fun t h =>
    ⟨(hu t h).1,_,(hu t h).2.2,by simp [hd.le]⟩
  refine follows_of_mesh (mul_div_cancel₀ T (by positivity : (n:ℝ) ≠ 0))
    (by positivity) rfl (le_refl ρ) he (fun t h => (hu t h).2.1) ?_ ha hsmall.le
    hp (fun i hi => (he' i hi).trans_lt (lt_min_iff.mp hb).1) hw
  intro t ht
  have hv := (ContinuousLinearMap.snd ℝ Param (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt
    t (hu t ht).2.2
  exact ⟨_,hv,(norm_snd_le _).trans (hA _ (mem_closedBall_zero_iff.mpr (hu t ht).1))⟩

end SingleControl.WavePacket.Word
