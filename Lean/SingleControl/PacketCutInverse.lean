module
public import SingleControl.PacketCutInverseRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two orientations of exactly the same control

Forward tracking is requested at half the working clearance. The inverse
is the literal reversal of this finite list, with each duration negated.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut

open WavePacket WavePacket.Word Set Filter
open scoped NNReal ContDiff Topology

variable {J : Type} {U K : Set ℝ} {w : J → ℝ → ℝ} {H : Ham}
    {d R κ T ε δ κ' : ℝ} {n : ℕ} {W : List (Leg U)} {b : ℝ × ℝ}

/-- Restore the full clearance of the forward tube. -/
theorem restore_clearance {v : ℝ → ℝ × ℝ}
    (ht : 0 < T) (hd : δ < min ε (κ/2))
    (hc : ∀ s ∈ Icc (0:ℝ) T, κ ≤ (v s).2)
    (hw : TracksPath b W T δ κ' n v) :
    TracksPath b W T ε κ n v := by
  obtain ⟨p,hp,hend,hstep⟩ := hw
  obtain ⟨hε,hκ⟩ := lt_min_iff.mp hd
  refine ⟨p,hp,hend.trans hε,?_⟩
  intro i hi
  have hsub : intervalTube v T δ κ' n i ⊆ intervalTube v T ε κ n i := by
    intro y hy
    refine ⟨?_,fun s hs => (hy.2 s hs).trans hε⟩
    obtain ⟨hl,hs⟩ := mesh_slot ht i hi
    have h := (hy.2 _ (left_mem_Icc.mpr hl)).trans hκ
    rw [Prod.dist_eq,max_lt_iff] at h
    have hv := h.2
    rw [Real.dist_eq,abs_lt] at hv
    linarith [hc _ (hs (left_mem_Icc.mpr hl)),hv.1]
  suffices ∀ {x y : ℝ × ℝ} {L : List (Leg U)},
      Route b (intervalTube v T δ κ' n i) L x y → Route b (intervalTube v T ε κ n i) L x y
      from this (hstep i hi)
  intro x y L hr
  induction hr with
  | nil hx => exact .nil (hsub hx)
  | leg l u hu hc => exact .leg l u hu (fun t ht => hsub (hc _ ht))
  | append _ _ ih ik => exact ih.append ik

/-- A quantitative upgrade that works for any sufficiently accurate
forward list. The cost of inversion uses only the target Lipschitz
constant, even if the list contains large intermediate velocities. -/
theorem motion_and_inverse {i₀ : J} {L : ℝ≥0}
    (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    (hd : 0 < d) (hr : d < R) (hz : ∀ x D, D ≤ d ∨ R ≤ D → H x D = 0)
    (hL : LipschitzWith L (field H))
    (hκ : 0 < κ) (ht : 0 < T) (hδ : 0 < δ)
    (he : δ + (δ+δ) * Real.exp (L*T) < min ε (min κ d / 2))
    (hw : Motion K w i₀ H d (min κ d / 2) T δ 1 n W) :
    Motion K w i₀ H d κ T ε 1 n W ∧ Motion K w i₀ H d κ T ε (-1) n (inverse W) := by
  have hk := lt_min hκ hd
  have hδ' : δ < min ε (min κ d / 2) :=
    lt_trans (lt_add_of_pos_right _ (by positivity)) he
  constructor
  · intro i t ht' z hz'
    obtain ⟨v,hv₀,hv,hfix,hstep⟩ := hw i t ht' z
      ((half_lt_self hk).le.trans ((min_le_left _ _).trans hz'))
    refine ⟨v,hv₀,hv,hfix,restore_clearance ht hδ' ?_ hstep⟩
    intro s _
    by_cases hlow : (v s).2 < d
    · let c : ℝ := if w i t = w i₀ t then 1 else 0
      have hs : ContDiff ℝ ∞ (fun y => c • field H y) :=
        (contDiff_const (c := c)).smul h.field_smooth
      have heq := Path.fixed (s := s) hs hv (by
        rw [field_off_band hz (Or.inl hlow),smul_zero])
      rw [← heq,hv₀]
      exact (min_le_left _ _).trans hz'
    exact (min_le_right _ _).trans (le_of_not_gt hlow)
  intro i t ht' z hz'
  let c : ℝ := if w i t = w i₀ t then 1 else 0
  let X : ℝ × ℝ → ℝ × ℝ := fun y => c • field H y
  have hX : LipschitzWith L X := by
    by_cases h₀ : w i t = w i₀ t
    · simpa [X,c,h₀] using hL
    · simpa [X,c,h₀] using
        (LipschitzWith.const' (α := ℝ × ℝ) (K := L) (0:ℝ × ℝ))
  obtain ⟨M,hM,hb⟩ := field_bounded h hp hz
  have hB (y) : ‖X y‖ ≤ M := by
    by_cases h₀ : w i t = w i₀ t
    · simpa [X,c,h₀] using hb y
    · simpa [X,c,h₀] using hM
  obtain ⟨_,_,hu⟩ := target_path h hp hd hr hz
  obtain ⟨u,h₀,hv,hmin,_⟩ := hu (-c) z
  have hc : -c = if w i t = w i₀ t then (-1:ℝ) else 0 := by
    unfold c; split <;> simp
  refine ⟨u,h₀,fun s => by rw [← hc]; exact hv s,?_,?_⟩
  · intro hne s
    have hs : ContDiff ℝ ∞ (fun y => (-c) • field H y) :=
      (contDiff_const (c := -c)).smul h.field_smooth
    exact (Path.fixed (s := s) hs hv (by simp [c,hne])).symm.trans h₀
  refine inverse_tracking (κ' := min (min κ d / 2) d) hX hM hB ht hδ hk he ?_ ?_ ?_
  · intro s
    simpa only [X,neg_smul] using hv s
  · intro s _
    rw [min_comm κ d]
    exact (min_le_min le_rfl hz').trans (hmin s)
  · intro x hx
    obtain ⟨v,hv₀,hv,_,hw'⟩ := hw i t ht' x hx
    exact ⟨v,hv₀,hv,hw'⟩

/-- One signed list for both tests, on all lifted angles and all initial
depths above κ. Every intermediate point of every leg in either orientation
obeys the tracking and clearance bounds of `WavePacket.Motion`. -/
theorem same_word [Fintype J] (i₀ : J) (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hn : ∀ t ∈ K, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) K ∨ ∀ t ∈ K, w i t ≠ w i₀ t)
    (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    (hd : 0 < d) (hr : d < R) (hz : ∀ x D, D ≤ d ∨ R ≤ D → H x D = 0)
    (hκ : 0 < κ) (ht : 0 < T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ F : List (Leg U),
      Motion K w i₀ H d κ T ε 1 n F ∧ Motion K w i₀ H d κ T ε (-1) n (inverse F) := by
  obtain ⟨L,hL⟩ := field_lipschitz h hp hz
  let r := min ε (min κ d / 2)
  have hr₀ : 0 < r := lt_min hε (half_pos (lt_min hκ hd))
  let δ := (r / 2) / (1 + 2 * Real.exp (L*T))
  have hδ : 0 < δ := by unfold δ; positivity
  have he' : δ + (δ+δ) * Real.exp (L*T) < r := by
    rw [show δ + (δ+δ) * Real.exp (L*T) = δ * (1+2*Real.exp (L*T)) by ring]
    unfold δ
    rw [div_mul_cancel₀ _ (by positivity)]
    exact half_lt_self hr₀
  filter_upwards [eventually_gt_atTop 0,
    signed_motion i₀ hu hk hs hw hn he h hp hd hr hz (half_pos (lt_min hκ hd)) ht hδ 1]
    with n hn' hword
  obtain ⟨F,hF⟩ := hword
  exact ⟨hn',F,motion_and_inverse h hp hd hr hz hL hκ ht hδ he' hF⟩

end SingleControl.PacketCut
