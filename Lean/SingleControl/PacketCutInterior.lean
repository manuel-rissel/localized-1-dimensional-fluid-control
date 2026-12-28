module
public import SingleControl.PacketCutReach
public import SingleControl.PacketCutStabilityClass

/-! # Persistence of deep starts with separate errors on all legs -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set Filter WavePacket WavePacket.Word
open scoped Topology

variable {U K : Set ℝ} {J : Type} {w : J → ℝ → ℝ} {j : J}
    {F : List (Leg U)} {b z x : Pt} {ε δ : ℝ} {steps : List (DeepStep U)}

/-- Shifts, including cuts, are allowed arbitrary displacement errors
relative to the start of each translation. -/
def InteriorRun (b z : Pt) (δ : ℝ) : List (DeepStep U) → Pt → Prop
  | [], x => 3 ≤ x.2 ∧ dist x z ≤ 2
  | .word W :: ps, x => Restarts b δ {p | 3 ≤ p.2 ∧ dist p z ≤ 2}
      (InteriorRun b z δ ps) W x
  | .shift θ V :: ps, x => ∀ H, ProbeErrors θ δ V H →
      (∀ v, ProbeVisit H v → 3 ≤ (x+v).2 ∧ dist (x+v) z ≤ 2) ∧
      InteriorRun b z δ ps (x + probeEnd H)

def StableAt (b : Pt) (ε δ : ℝ) (W : List (Leg U)) : Prop :=
  ∀ z x y : Pt, Route b (DeepTube z ε) W x y →
    Sync b (DeepTube z ε) 2 ε δ W x y x

theorem Levels.deep_stable [Fintype J] (h : Levels U K w j)
    (F : List (Leg U)) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ t ∈ K, StableAt (w i t,t) ε δ F := by
  obtain ⟨A,hA⟩ := weight_bound h.compact h.inside h.smooth
  filter_upwards [route_stability F A (by norm_num : (0:ℝ) < 2) he,
    show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin] with δ hs hd
  intro i t ht z x y hxy
  refine hs _ (hA i t ht) _ ?_ x y hxy x (by simpa using hd.le)
  intro p hp
  exact lt_of_lt_of_le (by norm_num) (hp p (by simpa using he.le)).1

def DeepStep.stable (b : Pt) (ε δ : ℝ) : DeepStep U → Prop
  | .word W => StableAt b ε δ W
  | .shift _ L => L.length * δ ≤ ε

theorem DeepRun.individual (h : DeepRun b z ε steps x) (hd : 0 < δ)
    (hs : ∀ p ∈ steps, p.stable b ε δ) : InteriorRun b z δ steps x := by
  induction steps generalizing x with
  | nil => exact h
  | cons p ps ih =>
    have hp := hs p List.mem_cons_self
    have ht := fun q hq => hs q (List.mem_cons_of_mem p hq)
    cases p with
    | word W =>
      obtain ⟨y,hy,hc⟩ := h.word
      exact (hp z x y hy).restarts (fun _ h => h) fun q hq => ih (hc q hq) ht
    | shift θ V =>
      intro H hH
      obtain ⟨hv,hq⟩ := h.probes hd.le hp hH
      exact ⟨hv,ih hq ht⟩

namespace Band
variable {P : Type} {B : Band J P} {W G : List (Leg B.U)} {a θ : ℝ} {s : P → ℝ}

def OldOne (B : Band J P) (K : Set ℝ) (θ δ : ℝ) (F : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z x : Pt, 5 ≤ z.2 → dist x z ≤ δ →
    InteriorRun (B.w i t,t) z δ [.word F,.shift θ [B.X i t]] x ∧
    InteriorRun (B.w i t,t) z δ [.shift θ [-(B.X i t)],.word (inverse F)] x

theorem DeepOne.individual [Fintype J] (h : B.DeepOne K θ ε W)
    (hb : Levels B.U K B.w B.j) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, B.OldOne K θ δ W := by
  filter_upwards [Ioo_mem_nhdsGT he,hb.deep_stable W he,hb.deep_stable (inverse W) he]
    with δ hd hf hg
  intro i t ht z x hz hx
  obtain ⟨fw,bw⟩ := h i t ht z x hz (hx.trans hd.2.le)
  exact ⟨fw.individual hd.1 (by simp [DeepStep.stable,hf i t ht,hd.2.le]),
    bw.individual hd.1 (by simp [DeepStep.stable,hg i t ht,hd.2.le])⟩

variable [Fintype P]

def OldTwo (B : Band J P) (K : Set ℝ) (a : ℝ) (s : P → ℝ)
    (θ δ : ℝ) (F G : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z x : Pt, 5 ≤ z.2 → dist x z ≤ δ →
    let X := B.X i t
    let L := Probe B.V s i t
    InteriorRun (B.w i t,t) z δ
      [.word F,.shift θ [a • X],.shift θ L,.word G,.shift θ [X]] x ∧
    InteriorRun (B.w i t,t) z δ
      [.shift θ [-X],.word (inverse G),.shift θ (undo L),.shift θ [-(a • X)],.word (inverse F)] x

theorem DeepTwo.individual [Fintype J] (h : B.DeepTwo K a s θ ε W G)
    (hb : Levels B.U K B.w B.j) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, B.OldTwo K a s θ δ W G := by
  filter_upwards [Ioo_mem_nhdsGT he,hb.deep_stable W he,hb.deep_stable (inverse W) he,
    hb.deep_stable G he,hb.deep_stable (inverse G) he,small_linear (Fintype.card P) he]
    with δ hd hf hf' hg hg' hn
  intro i t ht z x hz hx
  obtain ⟨fw,bw⟩ := h i t ht z x hz (hx.trans hd.2.le)
  have hv : (Fintype.card P : ℝ)*δ ≤ ε := by rw [mul_comm]; exact hn.le
  have hlen := probe_length B.V s i t
  exact ⟨fw.individual hd.1 (by simp [DeepStep.stable,hf i t ht,hg i t ht,hd.2.le,hlen.1,hv]),
    bw.individual hd.1 (by simp [DeepStep.stable,hf' i t ht,hg' i t ht,hd.2.le,hlen.2,hv])⟩

end Band
end SingleControl.PacketCut
