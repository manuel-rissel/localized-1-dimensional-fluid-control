module
public import SingleControl.PacketCutStabilityBand
public import SingleControl.PacketCutDrift

/-! # One restart tolerance after the lists have been chosen -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set Filter WavePacket WavePacket.Word
open scoped Topology

variable {U K : Set ℝ} {J : Type} {w : J → ℝ → ℝ} {j : J} {κ θ δ ε : ℝ}

namespace Band
variable {I : Type} {B : Band J I} {W G : List (Leg B.U)} {c l R d M a : ℝ}
    {s : I → ℝ}

def TestFirst (B : Band J I) (K : Set ℝ) (l θ δ : ℝ) (F : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z : Pt, l*θ^7/4 ≤ z.2 →
    LegTest (B.w i t,t) (inverse F) z (l*θ^7/4/8) δ (fun y => l*θ^7/4/8 < y.2)

def TestOne (B : Band J I) (K : Set ℝ) (c l R M θ ε δ : ℝ) (F : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z, Box c (l*θ^7) (R*θ^5) z → ∀ k : ℤ,
    LegTest (B.w i t,t) F (z + turn k) (l*θ^7/4/8) δ (fun p =>
      (i = B.j → Cut (B.X i t) p θ (1/2) ε (fun q => |q.2-1| ≤ θ*(M+1))) ∧
      (i ≠ B.j → Lost (B.X i t) p θ ε))

variable [Fintype I]

def TestTwo (B : Band J I) (K : Set ℝ) (a : ℝ) (s : I → ℝ)
    (c l R d M θ ε δ : ℝ) (F G : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z, Box c (l*θ^7) (R*θ^5) z → ∀ k : ℤ,
    LegTest (B.w i t,t) F (z + turn k) (l*θ^7/4/8) δ (fun p =>
      (¬ B.W i → Lost (a • B.X i t) p θ ε) ∧
      (B.W i → Cut (a • B.X i t) p θ (θ*d/2) ε (fun y =>
        ProbeTest (Probe B.V s i t) y θ (θ*d/2) δ (fun q =>
          LegTest (B.w i t,t) G q (θ*d/4/8) δ (B.Final θ d M ε i t)))))

def TestBack (B : Band J I) (K : Set ℝ) (s : I → ℝ) (d θ δ : ℝ) (G : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z : Pt, θ*d/4 ≤ z.2 →
    LegTest (B.w i t,t) (inverse G) z (θ*d/4/8) δ (fun y =>
      ProbeTest (undo (Probe B.V s i t)) y θ (θ*d/64) δ (fun q => θ*d/64 < q.2))

omit [Fintype I] in
theorem One.tubes [Fintype J] (h : B.One K c l R M θ ε W)
    (hf : B.BackFirst K l θ ε W) (hb : Levels B.U K B.w B.j)
    (hl : 0 < l) (ht : 0 < θ) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < ε ∧ B.TestOne K c l R M θ ε δ W ∧
      B.TestFirst K l θ δ W := by
  filter_upwards [Ioo_mem_nhdsGT he,h.individual hb hl ht he,hf.individual hb hl ht he]
    with δ hδ fw bw
  exact ⟨hδ.1,hδ.2,fw,bw⟩

theorem Two.tubes [Fintype J] (h : B.Two K a s c l R d M θ ε W G)
    (hf : B.BackFirst K l θ ε W) (hg : B.Back K s d θ ε G) (hb : Levels B.U K B.w B.j)
    (hl : 0 < l) (ht : 0 < θ) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < ε ∧ B.TestTwo K a s c l R d M θ ε δ W G ∧
      B.TestFirst K l θ δ W ∧ B.TestBack K s d θ δ G := by
  filter_upwards [Ioo_mem_nhdsGT he,h.individual hb hl ht hd he,
    hf.individual hb hl ht he,hg.individual hb ht hd he] with δ hδ fw bw bg
  exact ⟨hδ.1,hδ.2,fw,bw,bg⟩

end Band
end SingleControl.PacketCut
