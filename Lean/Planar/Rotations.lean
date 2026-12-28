module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Tactic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Translation by rotations and local interactions

In the flat chart of §5 the real plane is identified with the complex
numbers. Unit complex multipliers encode oriented rotations. The arc
argument only uses continuity and an endpoint distance, so it also applies
to paths whose chord lengths are not monotone.
-/

@[expose] public section
noncomputable section
namespace Planar.Rotations

open Set Filter
open scoped Topology

set_option maxHeartbeats 1000000

/-- Rotation around q when the complex multiplier a has modulus one. -/
def turn (q a x : ℂ) : ℂ := q + a * (x - q)

/-- Composition of rotations for inverse linear parts and different centres. -/
theorem two_turns (q d a b x : ℂ) (h : b * a = 1) :
    turn d b (turn q a x) = x + ((d - q) - b * (d - q)) := by
  unfold turn
  calc
    _ = (b * a) * (x - q) + (d + b * (q - d)) := by ring
    _ = _ := by rw [h]; ring

theorem turn_radius {b : ℂ} (hb : ‖b‖ = 1) (d x : ℂ) :
    ‖turn d b x - d‖ = ‖x - d‖ := by
  rw [turn, add_sub_cancel_left, norm_mul, hb, one_mul]

/-- Select the first point at a prescribed chord length after time s.
All earlier chords on the selected subarc are bounded by the same length. -/
theorem first_chord {γ : ℝ → ℂ} (hc : Continuous γ) {s r : ℝ}
    (hs : s ≤ 1) (hr : 0 < r) (he : r ≤ ‖γ 1 - γ s‖) :
    ∃ t ∈ Icc s 1, ‖γ t - γ s‖ = r ∧ ∀ u ∈ Icc s t, ‖γ u - γ s‖ ≤ r := by
  let f : ℝ → ℝ := fun u => ‖γ u - γ s‖
  have hf : Continuous f := (hc.sub continuous_const).norm
  have hl : f s ≤ r := by simpa [f] using hr.le
  obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hs hf.continuousOn
    (show r ∈ Icc (f s) (f 1) from ⟨hl, he⟩)
  let K := Icc s 1 ∩ {u | f u = r}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  have hn : K.Nonempty := ⟨v, hv, hv'⟩
  obtain ⟨t, ht, hmin⟩ := hk.exists_isMinOn hn continuousOn_id
  refine ⟨t, ht.1, ht.2, ?_⟩
  intro u hu
  change f u ≤ r
  by_contra! h
  obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc hu.1 hf.continuousOn
    (show r ∈ Icc (f s) (f u) from ⟨hl, h.le⟩)
  have hwK : w ∈ K := ⟨⟨hw.1, hw.2.trans (hu.2.trans ht.1.2)⟩, hw'⟩
  have htw : t ≤ w := hmin hwK
  have hut : u = t := le_antisymm hu.2 (htw.trans hw.2)
  have hte : f t = r := ht.2
  exact h.ne ((congrArg f hut).trans hte).symm

/-- At the intermediate chord w the two vectors w and w − v have the
same length. Division gives the second unit multiplier explicitly. -/
theorem circle_multiplier {v w : ℂ} (h : ‖v - w‖ = ‖w‖) (hw : 0 < ‖w‖) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ b * a = 1 ∧ w - b * w = v := by
  let b := (w - v) / w
  have hb : ‖b‖ = 1 := by
    change ‖(w - v) / w‖ = 1
    rw [norm_div, norm_sub_rev, h, div_self hw.ne']
  have hb' : b ≠ 0 := norm_pos_iff.mp (by rw [hb]; norm_num)
  refine ⟨b⁻¹, b, by rw [norm_inv, hb, inv_one], hb, mul_inv_cancel₀ hb', ?_⟩
  dsimp [b]
  rw [div_mul_cancel₀ _ (norm_pos_iff.mp hw), sub_sub_cancel]

/-- The displacement disk is centred at 7/5 times the endpoint chord. -/
def offset (w : ℂ) : ℂ := (7 / 5 : ℝ) • w

theorem offset_norms {w : ℂ} {ρ : ℝ} (hw : ‖w‖ = 5 * ρ) :
    ‖offset w‖ = 7 * ρ ∧ ‖offset w - w‖ = 2 * ρ := by
  have h : offset w - w = (2 / 5 : ℝ) • w := by
    rw [offset, show (7 / 5 : ℝ) = 2 / 5 + 1 by norm_num, add_smul, one_smul,
      add_sub_cancel_right]
  constructor
  · rw [offset, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 5), hw]
    ring
  · rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5), hw]
    ring

/-- A path of possible centres and an admissible pair of consecutive rotations. -/
def Reach (D : Set ℂ) (p : ℂ) (ρ : ℝ) (z : ℂ) : Prop :=
  ∃ q ∈ D, ∃ d ∈ D, ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ b * a = 1 ∧
    ‖p - q‖ = ρ ∧ ρ ≤ ‖turn q a p - d‖ ∧ ‖turn q a p - d‖ < 7 * ρ ∧
    ∀ x : ℂ, turn d b (turn q a x) = x + (z - p)

/-- The geometric part of the translation argument, including both radial constraints
on the centres. The path can be any parametrisation of the permitted arc
starting at p and reaching distance at least 6ρ. -/
theorem coverage {D : Set ℂ} {γ : ℝ → ℂ} {p : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hc : Continuous γ) (hD : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D)
    (hp : γ 0 = p) (he : 6 * ρ ≤ ‖γ 1 - p‖) :
    ∃ z₀ : ℂ, ‖z₀ - p‖ = 7 * ρ ∧ ∀ z : ℂ, ‖z - z₀‖ < 3 * ρ → Reach D p ρ z := by
  obtain ⟨s, hs, hs', _⟩ := first_chord hc zero_le_one hρ
    (by rw [hp]; linarith)
  let q := γ s
  have hq : ‖q - p‖ = ρ := by rw [hp] at hs'; exact hs'
  have hel : 5 * ρ ≤ ‖γ 1 - γ s‖ := by
    change 5 * ρ ≤ ‖γ 1 - q‖
    linarith [norm_sub_le_norm_sub_add_norm_sub (γ 1) q p]
  obtain ⟨t, ht, ht', htmax⟩ := first_chord hc hs.2 (by linarith : 0 < 5 * ρ) hel
  let u := offset (γ t - q)
  obtain ⟨hu, hu'⟩ := offset_norms ht'
  change ‖u‖ = 7 * ρ at hu
  change ‖u - (γ t - q)‖ = 2 * ρ at hu'
  refine ⟨p + u, by rw [add_sub_cancel_left, hu], ?_⟩
  intro z hz
  let v := z - p
  have hclose : ‖v - u‖ < 3 * ρ := by
    simpa only [v, sub_add_eq_sub_sub] using hz
  have hv : 4 * ρ < ‖v‖ := by
    linarith [norm_sub_norm_le u v, norm_sub_rev u v]
  let f : ℝ → ℝ := fun l => ‖γ l - q‖ - ‖v - (γ l - q)‖
  have hf : Continuous f := (hc.sub continuous_const).norm.sub
    (continuous_const.sub (hc.sub continuous_const)).norm
  have hfs : f s ≤ 0 := by simp [f, q]
  have hft : 0 ≤ f t := by
    change 0 ≤ ‖γ t - q‖ - ‖v - (γ t - q)‖
    change ‖γ t - q‖ = 5 * ρ at ht'
    linarith [norm_sub_le_norm_sub_add_norm_sub v u (γ t - q)]
  obtain ⟨l, hl, hl'⟩ := intermediate_value_Icc ht.1 hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f s) (f t) from ⟨hfs, hft⟩)
  let d := γ l
  let w := d - q
  change ‖w‖ - ‖v - w‖ = 0 at hl'
  have hw : ‖v - w‖ = ‖w‖ := (sub_eq_zero.mp hl').symm
  have hwu : ‖w‖ ≤ 5 * ρ := htmax l hl
  have hwl : 2 * ρ < ‖w‖ := by
    have htri : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v - w) w
    linarith
  obtain ⟨a, b, ha, hb, hab, hvw⟩ := circle_multiplier hw (by linarith)
  have hmove (x : ℂ) : turn d b (turn q a x) = x + (z - p) := by
    rw [two_turns q d a b x hab]
    exact congrArg (fun y : ℂ => x + y) hvw
  have hrad : ‖turn q a p - d‖ = ‖(v - w) - (q - p)‖ := by
    rw [← turn_radius hb d (turn q a p), hmove]
    have heq : p + (z - p) - d = (v - w) - (q - p) := by
      dsimp [v, w]
      ring
    rw [heq]
  refine ⟨q, hD s hs, d, hD l ⟨hs.1.trans hl.1, hl.2.trans ht.2⟩,
    a, b, ha, hb, hab, (norm_sub_rev p q).trans hq, ?_, ?_, hmove⟩
  · linarith [norm_sub_norm_le (v - w) (q - p)]
  · linarith [norm_sub_le (v - w) (q - p)]

/-- Separation of each moving support disk from the original one. -/
theorem separated {p z₀ z x : ℂ} {ρ : ℝ}
    (h₀ : ‖z₀ - p‖ = 7 * ρ) (hz : ‖z - z₀‖ < 3 * ρ)
    (hx : ‖x - z‖ < ρ) : ρ < ‖x - p‖ := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub z₀ z p
  have h₂ := norm_sub_le_norm_sub_add_norm_sub z x p
  rw [norm_sub_rev z₀ z] at h₁
  rw [norm_sub_rev z x] at h₂
  linarith [norm_nonneg (x - z)]

/-- When the inner radius bound is an equality, the two open
disks still have empty intersection. -/
theorem half_turn_separation {y d x : ℂ} {ρ : ℝ}
    (hd : ρ ≤ ‖y - d‖) (hx : ‖x - y‖ < ρ) : ρ < ‖x - turn d (-1) y‖ := by
  have h : ‖y - turn d (-1) y‖ = 2 * ‖y - d‖ := by
    have heq : y - turn d (-1) y = 2 * (y - d) := by unfold turn; ring
    rw [heq, norm_mul]
    norm_num
  have htri := norm_sub_le_norm_sub_add_norm_sub y x (turn d (-1) y)
  rw [norm_sub_rev y x] at htri
  linarith

theorem inside_core {y d x : ℂ} {ρ : ℝ}
    (hd : ‖y - d‖ < 7 * ρ) (hx : ‖x - y‖ < ρ) : ‖x - d‖ < 8 * ρ := by
  linarith [norm_sub_le_norm_sub_add_norm_sub x y d]

/-- The union of the radius-ρ disks around the final centres covers
the full radius-4ρ disk, all of which stays inside the chart. -/
theorem disk_in_chart {D Ω : Set ℂ} {p z₀ : ℂ} {ρ : ℝ}
    (hD : ∀ d ∈ D, ∀ x : ℂ, ‖x - d‖ < 8 * ρ → x ∈ Ω)
    (hreach : ∀ z : ℂ, ‖z - z₀‖ < 3 * ρ → Reach D p ρ z) :
    ∀ x : ℂ, ‖x - z₀‖ < 4 * ρ → x ∈ Ω := by
  intro x hx
  let z := z₀ + (3 / 4 : ℝ) • (x - z₀)
  have hz : ‖z - z₀‖ < 3 * ρ := by
    rw [show z - z₀ = (3 / 4 : ℝ) • (x - z₀) from add_sub_cancel_left _ _,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    linarith
  have hxz : ‖x - z‖ < ρ := by
    have heq : x - z = (1 / 4 : ℝ) • (x - z₀) := by
      change x - (z₀ + (3 / 4 : ℝ) • (x - z₀)) = _
      rw [sub_add_eq_sub_sub, show (1 / 4 : ℝ) = 1 - 3 / 4 by norm_num,
        sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  obtain ⟨q, _, d, hd, a, b, _, hb, _, _, _, hu, hm⟩ := hreach z hz
  have hzd : ‖z - d‖ < 7 * ρ := by
    rw [← turn_radius hb d (turn q a p), hm, show p + (z - p) = z by ring] at hu
    exact hu
  exact hD d hd x (inside_core hzd hxz)

section Differences
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Subtracting the initial profile gives the rotated difference. The variable U
denotes the jointly rotated pair of smaller vortices. -/
theorem eliminate_large (E : Submodule ℝ V) {A M C U : V}
    (hW : A + M + C ∈ E) (hU : A + U ∈ E) : U - M - C ∈ E := by
  have heq : U - M - C = (A + U) - (A + M + C) := by abel
  rw [heq]
  exact E.sub_mem hU hW

/-- The argument of copy is the rigid motion carrying the original field.
Only its values on the identity and orientation-preserving motions are used. -/
def Rigid (F : ℂ → ℂ) : Prop :=
  ∃ a r : ℂ, ‖a‖ = 1 ∧ ∀ x : ℂ, F x = a * x + r

/-- The rotation rule specialised to a steady centre field Y and a negative
copy of the small vortex. The original vortex does not have to belong to E. -/
def RotationRule (E : Submodule ℝ V) (D : Set ℂ) (p : ℂ) (ρ : ℝ)
    (Y : ℂ → V) (copy : (ℂ → ℂ) → V) : Prop :=
  ∀ d ∈ D, ∀ F : ℂ → ℂ, Rigid F → ∀ b : ℂ, ‖b‖ = 1 →
    ρ ≤ ‖F p - d‖ → ‖F p - d‖ < 7 * ρ →
    Y d - copy F ∈ E → Y d - copy (turn d b ∘ F) ∈ E

theorem rotate_difference {E : Submodule ℝ V} {D : Set ℂ} {p d b : ℂ} {ρ : ℝ}
    {Y : ℂ → V} {copy : (ℂ → ℂ) → V} {F : ℂ → ℂ}
    (hrule : RotationRule E D p ρ Y copy) (hd : d ∈ D)
    (hY : Y d - copy id ∈ E) (hF : Rigid F) (hb : ‖b‖ = 1)
    (hl : ρ ≤ ‖F p - d‖) (hu : ‖F p - d‖ < 7 * ρ)
    (hcopy : copy F - copy id ∈ E) :
    copy (turn d b ∘ F) - copy id ∈ E := by
  have h : Y d - copy F ∈ E := by
    rw [show Y d - copy F = (Y d - copy id) - (copy F - copy id) by abel]
    exact E.sub_mem hY hcopy
  have h' := hrule d hd F hF b hb hl hu h
  rw [show copy (turn d b ∘ F) - copy id =
    (Y d - copy id) - (Y d - copy (turn d b ∘ F)) by abel]
  exact E.sub_mem hY h'

/-- Two rotations give a difference of translates without requiring either copy separately. -/
theorem translate_difference {E : Submodule ℝ V} {D : Set ℂ} {p z : ℂ} {ρ : ℝ}
    {Y : ℂ → V} {copy : (ℂ → ℂ) → V}
    (hρ : 0 < ρ) (hrule : RotationRule E D p ρ Y copy)
    (hY : ∀ d ∈ D, Y d - copy id ∈ E) (hz : Reach D p ρ z) :
    copy (fun x => x + (z - p)) - copy id ∈ E := by
  obtain ⟨q, hq, d, hd, a, b, ha, hb, _, hrad, hl, hu, hmove⟩ := hz
  have hi : Rigid id := ⟨1, 0, norm_one, by intro x; simp⟩
  have hr : Rigid (turn q a) := ⟨a, q - a * q, ha, by intro x; unfold turn; ring⟩
  have h₁ : copy (turn q a) - copy id ∈ E :=
    rotate_difference hrule hq (hY q hq) hi ha hrad.ge
      (show ‖p - q‖ < 7 * ρ by linarith) (by change copy id - copy id ∈ E; rw [sub_self]; exact E.zero_mem)
  have h₂ := rotate_difference hrule hd (hY d hd) hr hb hl hu h₁
  have heq : turn d b ∘ turn q a = fun x => x + (z - p) := funext hmove
  rw [heq] at h₂
  exact h₂

/-- The arc and the two rotations give a disk of translation differences.
No individual translate is assumed to belong to E. -/
theorem translation_disk {E : Submodule ℝ V} {D : Set ℂ} {p : ℂ} {ρ : ℝ}
    {γ : ℝ → ℂ} {A M : V} {U : ℂ → V} {copy : (ℂ → ℂ) → V}
    (hρ : 0 < ρ) (hc : Continuous γ) (hD : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D)
    (hp : γ 0 = p) (he : 6 * ρ ≤ ‖γ 1 - p‖)
    (hW : A + M + copy id ∈ E) (hU : ∀ d ∈ D, A + U d ∈ E)
    (hrule : RotationRule E D p ρ (fun d => U d - M) copy) :
    ∃ z₀ : ℂ, ‖z₀ - p‖ = 7 * ρ ∧ ∀ z : ℂ, ‖z - z₀‖ < 3 * ρ →
      copy (fun x => x + (z - p)) - copy id ∈ E := by
  obtain ⟨z₀, h₀, hz⟩ := coverage hρ hc hD hp he
  refine ⟨z₀, h₀, fun z h => translate_difference hρ hrule ?_ (hz z h)⟩
  exact fun d hd => eliminate_large E hW (hU d hd)

end Differences

/-- The closure argument for the weighted exponentials. Given the weighted exponentials in
a closed complex subspace, division is needed only on the dense set of
nonzero frequencies. Every limit of finite sums of exponentials then
belongs to the same space. The integral representation of the weighted
exponentials and Fourier inversion are separate analytic steps. -/
theorem frequency_closure {Ξ G : Type*} [TopologicalSpace Ξ] [TopologicalSpace G]
    [AddCommGroup G] [Module ℂ G] (S : Submodule ℂ G) (hs : IsClosed (S : Set G))
    (a : Ξ → ℂ) (e : Ξ → G) (hd : Dense {ξ | a ξ ≠ 0}) (he : Continuous e)
    (hw : ∀ ξ, a ξ • e ξ ∈ S) :
    closure (Submodule.span ℂ (Set.range e) : Set G) ⊆ (S : Set G) := by
  have hgood : {ξ | a ξ ≠ 0} ⊆ e ⁻¹' (S : Set G) := by
    intro ξ hξ
    change a ξ ≠ 0 at hξ
    change e ξ ∈ S
    simpa only [inv_smul_smul₀ hξ] using S.smul_mem (a ξ)⁻¹ (hw ξ)
  have hall := closure_minimal hgood (hs.preimage he)
  have hspan : Submodule.span ℂ (Set.range e) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ξ, rfl⟩
    exact hall (hd ξ)
  exact closure_minimal (fun _ hx => hspan hx) hs

section Interactions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The polarization identity for a symmetric bilinear interaction. Steadiness and
disjoint supports enter as diagonal and mixed zeroes, respectively. -/
theorem eliminate_anchor {L : V →ₗ[ℝ] V →ₗ[ℝ] V} {E : Submodule ℝ V}
    (hsym : ∀ x y, L x y = L y x)
    (hrule : ∀ x y, x ∈ E → L x x = 0 → y ∈ E → L x y ∈ E)
    {X Y C : V} (hx : X - C ∈ E) (hy : Y - C ∈ E)
    (hxx : L X X = 0) (hcc : L C C = 0) (hxc : L X C = 0)
    (hyc : L Y C = 0) : L X Y ∈ E := by
  have hcx := (hsym C X).trans hxc
  have hcy := (hsym C Y).trans hyc
  have hsteady : L (X - C) (X - C) = 0 := by
    simp only [map_sub, LinearMap.sub_apply, hxx, hxc, hcx, hcc, sub_zero]
  have heq : L (X - C) (Y - C) = L X Y := by
    simp only [map_sub, LinearMap.sub_apply, hxc, hcy, hcc, sub_zero]
  rw [← heq]
  exact hrule _ _ hx hsteady hy

/-- Fields supported in the open disk of radius t. -/
def Inside (S : V → Set ℂ) (z₀ : ℂ) (t : ℝ) (u : V) : Prop :=
  ∀ x ∈ S u, ‖x - z₀‖ < t

/-- Finite linear combinations of translates with centres in the indicated disk. -/
def sums (C : ℂ → V) (z₀ : ℂ) (R : ℝ) : Submodule ℝ V :=
  Submodule.span ℝ (C '' {z : ℂ | ‖z - z₀‖ < R})

variable [TopologicalSpace V] {F : Type*} [TopologicalSpace F]

/-- The two analytical inputs are separate. The first approximates the
local restriction of one factor. The second passes from local convergence
to convergence of the interaction with the fixed factor. -/
theorem local_limit {E : Submodule ℝ V} (hclosed : IsClosed (E : Set V))
    {C : ℂ → V} {z₀ : ℂ} {R : ℝ} {u : V} (A : V →ₗ[ℝ] V) (res : V → F)
    (hgen : ∀ z : ℂ, ‖z - z₀‖ < R → A (C z) ∈ E)
    (happrox : ∃ f : ℕ → V, (∀ n, f n ∈ sums C z₀ R) ∧
      Tendsto (fun n => res (f n)) atTop (𝓝 (res u)))
    (hpass : ∀ f : ℕ → V, Tendsto (fun n => res (f n)) atTop (𝓝 (res u)) →
      Tendsto (fun n => A (f n)) atTop (𝓝 (A u))) : A u ∈ E := by
  obtain ⟨f, hf, ht⟩ := happrox
  have hspan : sums C z₀ R ≤ E.comap A := by
    unfold sums
    apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact hgen z hz
  exact hclosed.mem_of_tendsto (hpass f ht) (Eventually.of_forall fun n => hspan (hf n))

/-- The two radii in the mixed interaction argument are used in different orders.
The test class T represents the smooth compactly supported solenoidal
fields on the inner disk. The map res t represents restriction in the
local C² topology. One may take V to be the smooth velocity space
with the topology induced by the H¹ norm of the target space.
The Fourier approximation and the product estimate are hypotheses. -/
theorem local_interactions {E : Submodule ℝ V} (hclosed : IsClosed (E : Set V))
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V) (hsym : ∀ x y, L x y = L y x)
    (hrule : ∀ x y, x ∈ E → L x x = 0 → y ∈ E → L x y ∈ E)
    (S : V → Set ℂ) (hoff : ∀ x y, Disjoint (S x) (S y) → L x y = 0)
    {C : ℂ → V} {c : V} {p z₀ : ℂ} {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (h₀ : ‖z₀ - p‖ = 7 * ρ) (hc : Inside S p r c) (hcc : L c c = 0)
    (hsupp : ∀ z : ℂ, ‖z - z₀‖ < 3 * ρ → Inside S z r (C z))
    (hsteady : ∀ z : ℂ, ‖z - z₀‖ < 3 * ρ → L (C z) (C z) = 0)
    (hdiff : ∀ z : ℂ, ‖z - z₀‖ < 3 * ρ → C z - c ∈ E)
    (T : Set V) (hT : ∀ u ∈ T, Inside S z₀ (ρ - r) u)
    (res : ℝ → V → F)
    (happrox : ∀ t : ℝ, 0 < t → t ≤ 2 * ρ → ∀ u ∈ T,
      ∃ f : ℕ → V, (∀ n, f n ∈ sums C z₀ (t + r)) ∧
        Tendsto (fun n => res t (f n)) atTop (𝓝 (res t u)))
    (hpass : ∀ t : ℝ, 0 < t → t ≤ 2 * ρ → ∀ y : V, Inside S z₀ t y →
      ∀ u : V, ∀ f : ℕ → V, Tendsto (fun n => res t (f n)) atTop (𝓝 (res t u)) →
        Tendsto (fun n => L y (f n)) atTop (𝓝 (L y u))) :
    ∀ u ∈ T, ∀ v ∈ T, L u v ∈ E := by
  have hmix (z : ℂ) (hz : ‖z - z₀‖ < 3 * ρ) : L (C z) c = 0 := by
    apply hoff
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    exact (not_lt_of_ge (hrρ.trans (separated h₀ hz ((hsupp z hz x hx).trans hrρ))).le)
      (hc x hx')
  have hpair (w z : ℂ) (hw : ‖w - z₀‖ < 3 * ρ) (hz : ‖z - z₀‖ < 3 * ρ) :
      L (C w) (C z) ∈ E :=
    eliminate_anchor hsym hrule (hdiff w hw) (hdiff z hz) (hsteady w hw) hcc
      (hmix w hw) (hmix z hz)
  intro u hu v hv
  have hfirst (w : ℂ) (hw : ‖w - z₀‖ < ρ) : L u (C w) ∈ E := by
    have hw' : ‖w - z₀‖ < 3 * ρ := by linarith
    have hsw : Inside S z₀ (2 * ρ) (C w) := by
      intro x hx
      linarith [hsupp w hw' x hx, norm_sub_le_norm_sub_add_norm_sub x w z₀]
    rw [hsym u (C w)]
    exact local_limit (C := C) (z₀ := z₀) (R := 2 * ρ + r) (u := u)
      hclosed (L (C w)) (res (2 * ρ))
      (fun z hz => hpair w z hw' (by linarith))
      (happrox (2 * ρ) (by linarith) le_rfl u hu)
      (hpass (2 * ρ) (by linarith) le_rfl (C w) hsw u)
  exact local_limit (C := C) (z₀ := z₀) (R := (ρ - r) + r) (u := v)
    hclosed (L u) (res (ρ - r))
    (fun w hw => hfirst w (by linarith))
    (happrox (ρ - r) (by linarith) (by linarith) v hv)
    (hpass (ρ - r) (by linarith) (by linarith) u (hT u hu) v)

end Interactions
end Planar.Rotations
