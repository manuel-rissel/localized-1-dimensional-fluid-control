module

public import SingleControl.CollarPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Choosing the common lists before taking the wavelength to zero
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


variable [Fintype J] [Fintype P]

theorem ready (hb : ∀ i, ∀ t ∈ B.U, ‖(B.w i t,t)‖ ≤ N)
    (h : B.Ready K a b d r M α) (hc : 0 < c) (ha : 2*c < Real.pi)
    (hl : 0 < l) (hs : PacketCut.Scale c l R a B.m d r M θ) (he : Fits c l r θ ε) :
    ∃ F G, B.First K c l θ ε (θ*d) F ∧ B.Second K c d θ ε G ∧
      B.Two K a b c l R d M θ ε F G ∧
      Margin B (l*θ^7/4) ε F ∧ Margin B (θ*d/4) ε G := by
  have hm := mul_lt_mul_of_pos_left h.rp.2 hs.pos
  have hp := mul_pos hs.pos h.dp
  obtain ⟨F,hF,hi,hf⟩ := launch hb h.lev hc ha hl h.ap hs he (h := θ*d)
    (by linarith) (by linarith [hs.low])
  obtain ⟨G,hG,hj,hg⟩ := carry hb h ha hs he
  exact ⟨F,G,hF,hG,h.combine hs he hf hg,hi,hj⟩

/-- The model data include all-band inverse margins. Their uniformity
is needed where the selector interpolates between one and zero. -/
theorem two_cuts (B : PacketCut.Band J P)
    (hw : ∀ i, ∀ t ∈ B.U, ‖(B.w i t,t)‖ ≤ N)
    (hd : 0 < d) (hm : 10*d < B.m)
    {A : ℝ} (hA : 0 < A) (D : ℝ → P → ℝ) (hb : ∀ u, 0 < u → u < A → ∀ p, 0 < D u p)
    (hc : 0 < c) (ha : 2*c < Real.pi) (hl : 0 < l) (hR : 0 < R) :
    ∃ (a : ℝ) (b : P → ℝ) (r M α L H : ℝ), a < A ∧ (∀ p, b p < D a p) ∧
      L < B.t₀ ∧ B.t₀ < H ∧
      let K := Icc L H
      B.Ready K a b d r M α ∧
      ∀ᶠ θ : ℝ in 𝓝[>] 0, PacketCut.Scale c l R a B.m d r M θ ∧
        ∀ᶠ ε : ℝ in 𝓝[>] 0, Fits c l r θ ε ∧
          ∃ F G, B.First K c l θ ε (θ*d) F ∧ B.Second K c d θ ε G ∧
            B.Two K a b c l R d M θ ε F G ∧
            Margin B (l*θ^7/4) ε F ∧ Margin B (θ*d/4) ε G := by
  obtain ⟨a,b,r,M,α,L,H,ha',hb',hL,hH,h⟩ := B.prepare hd hm hA D hb
  refine ⟨a,b,r,M,α,L,H,ha',hb',hL,hH,h,?_⟩
  filter_upwards [scales hc hl hR h.ap B.flux hd h.rp.1 h.mp] with θ hs
  refine ⟨hs,?_⟩
  filter_upwards [fits hc hl h.rp.1 hs.pos] with ε he
  exact ⟨he,ready hw h hc ha hl hs he⟩

end SingleControl.CollarWave.Edge
