module

public import SingleControl.CollarSelector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The reversed physical list on the whole active band
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave.Edge
open Set Filter Topology
open WavePacket WavePacket.Word PacketCut
open scoped ContDiff NNReal

set_option maxHeartbeats 800000

variable {J P : Type} {U K : Set ℝ} {w : J → ℝ → ℝ} {j : J}
  {A d R κ ε T c N l r θ m a M α : ℝ} {H H' : Ham} {B : PacketCut.Band J P}
  {W G : List (Leg U)} {b : P → ℝ}


variable [Fintype J]

theorem compile (B : PacketCut.Band J P)
    (hb : ∀ i, ∀ t ∈ B.U, ‖(B.w i t,t)‖ ≤ N)
    (hk : IsCompact K) (hi : K ⊆ B.U) (h : Localized H A d R)
    (hd : 0 < d) (hr : d < R) (hκ : 0 < κ) (ht : 0 < T) (he : 0 < ε) :
    ∃ W : List (Leg B.U), Compiled K B.w B.j H d κ T ε W ∧
      ∀ t ∈ B.U, ∃ H' : Ham, Localized H' A d R ∧
        Compiled {t} B.w B.j H' d κ T ε W := by
  obtain ⟨L,hL⟩ := field_lipschitz h.smooth h.periodic h.zero
  let r := min ε (min κ d / 2)
  have hr₀ : 0 < r := lt_min he (half_pos (lt_min hκ hd))
  let δ := (r / 2) / (1 + 2 * Real.exp (L*T))
  have hδ : 0 < δ := by unfold δ; positivity
  have he' : δ + (δ+δ) * Real.exp (L*T) < r := by
    rw [show δ + (δ+δ) * Real.exp (L*T) = δ * (1+2*Real.exp (L*T)) by ring]
    unfold δ
    rw [div_mul_cancel₀ _ (by positivity)]
    exact half_lt_self hr₀
  obtain ⟨χ,hχ,hχ',hwords⟩ := motion B hb hk hi h hd hr (half_pos (lt_min hκ hd)) ht hδ
  obtain ⟨n,hn,W,hW⟩ := ((eventually_gt_atTop 0).and hwords).exists
  have h₁ (t : ℝ) (h₀ : t ∈ B.U) :=
    motion_and_inverse (localized h (χ t)).smooth (localized h (χ t)).periodic hd hr
      (localized h (χ t)).zero (lip hL (hχ' t)) hκ ht hδ he' (hW _ h₀)
  refine ⟨tiles W n,⟨n,hn,W,rfl,motion_of_scaled ?_,motion_of_scaled ?_⟩,?_⟩
  · intro t ht
    simpa only [hχ t ht,scaled_one] using (h₁ t (hi ht)).1
  · intro t ht
    simpa only [hχ t ht,scaled_one] using (h₁ t (hi ht)).2
  intro t ht
  exact ⟨_,localized h (χ t),n,hn,W,rfl,h₁ t ht⟩

theorem pair (B : PacketCut.Band J P)
    (hb : ∀ i, ∀ t ∈ B.U, ‖(B.w i t,t)‖ ≤ N)
    (hk : IsCompact K) (hi : K ⊆ B.U) (h : Localized H A d R) (h' : Localized H' A d R)
    (ha : A < Real.pi) (hd : 0 < d) (hr : d < R) (hR : R ≤ 2)
    (ht : 0 < T) (he : ε ∈ Ioo (0:ℝ) 1) (hes : ε < d/4) :
    ∃ F : List (Leg B.U), Pair K B.w B.j H H' A d R d T ε F ∧
      Full B.U B.w d F ∧ Full B.U B.w d (inverse F) := by
  obtain ⟨F,hF,hf⟩ := compile B hb hk hi h hd hr (half_pos hd) ht he.1
  obtain ⟨G,hG,hg⟩ := compile B hb hk hi h' hd hr (half_pos hd) zero_lt_one he.1
  have ha' (t) (ht' : t ∈ B.U) :
      Full {t} B.w d (F ++ G) ∧ Full {t} B.w d (inverse (F ++ G)) := by
    obtain ⟨H₁,h₁,h₁'⟩ := hf t ht'
    obtain ⟨H₂,h₂,h₂'⟩ := hg t ht'
    exact Pair.clear (H := H₁) (L := H₂)
      ⟨h₁,h₂,ha,hR,hd,le_rfl,ht,he,hes,F,G,rfl,h₁',h₂'⟩
  exact ⟨_,⟨h,h',ha,hR,hd,le_rfl,ht,he,hes,F,G,rfl,hF,hG⟩,
    fun i t ht' => (ha' t ht').1 i t (mem_singleton _),
    fun i t ht' => (ha' t ht').2 i t (mem_singleton _)⟩

end SingleControl.CollarWave.Edge
