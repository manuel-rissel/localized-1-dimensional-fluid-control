module
public import SingleControl.PacketCutPair
public import SingleControl.PacketCutInverse

/-! # From a pair of cutoffs to one list and its actual inverse -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set WavePacket WavePacket.Word

variable {J : Type} [Fintype J] {U K : Set ℝ} {w : J → ℝ → ℝ} {j : J}
    {A d κ R T ε : ℝ} {H L : Ham}

theorem Levels.compile (h : Levels U K w j) (hh : Localized H A d R)
    (hd : 0 < d) (hr : d < R) (hk : 0 < κ) (ht : 0 < T) (he : 0 < ε) :
    ∃ F : List (Leg U), Compiled K w j H d κ T ε F := by
  obtain ⟨n,hn,W,hf,hb⟩ := (same_word j h.openSet h.compact h.inside h.smooth h.nonzero
    h.ties hh.smooth hh.periodic hd hr hh.zero hk ht he).exists
  exact ⟨_,n,hn,W,rfl,hf,hb⟩

theorem Levels.pair (h : Levels U K w j) (hh : Localized H A d R) (hl : Localized L A d R)
    (ha : A < Real.pi) (hd : 0 < d) (hr : d < R) (hR : R ≤ 2)
    (ht : 0 < T) (he : ε ∈ Ioo (0:ℝ) 1) (hes : ε < d/4) :
    ∃ F : List (Leg U), Pair K w j H L A d R d T ε F := by
  obtain ⟨F,hF⟩ := h.compile hh hd hr (half_pos hd) ht he.1
  obtain ⟨G,hG⟩ := h.compile hl hd hr (half_pos hd) zero_lt_one he.1
  exact ⟨_,hh,hl,ha,hR,hd,le_rfl,ht,he,hes,F,G,rfl,hF,hG⟩

end SingleControl.PacketCut
