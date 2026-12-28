module

public import SingleControl.CollarCompile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Both model lists with inverse margins on the entire band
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


def Margin (B : PacketCut.Band J P) (κ ε : ℝ) (W : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ B.U, ∀ z : Pt, κ ≤ z.2 →
    Robust (B.w i t,t) (inverse W) z (κ/8) ε (fun y => κ/8 < y.2)

theorem margin {W : List (Leg B.U)} (h : Full B.U B.w κ (inverse W))
    (he : ε < κ/8) (he' : ε < 1) : Margin B κ ε W := by
  intro i t ht z hz
  obtain ⟨y,hy,_⟩ := h _ _ ht _ hz
  exact Passage.robust (P := fun y => κ/4 < y.2) ⟨y,hy,(route_end hy).1⟩
    he he' fun _ h₀ _ h' => by linarith [(abs_le.mp (coords h').2).1]

theorem launch [Fintype J] {h : ℝ} (hw : ∀ i, ∀ t ∈ B.U, ‖(B.w i t,t)‖ ≤ N)
    (hb : Levels B.U K B.w B.j) (hc : 0 < c)
    (ha : 2*c < Real.pi) (hl : 0 < l) (hp : 0 < a)
    (hs : PacketCut.Scale c l R a B.m d r M θ) (he : Fits c l r θ ε)
    (hh : θ*r/16 < h) (hh' : h ≤ 1) :
    ∃ W, B.First K c l θ ε h W ∧ Margin B (l*θ^7/4) ε W ∧ B.Launched K a c l R r θ ε h W := by
  have ht := hs.pos
  have hlow : 0 < l*θ^7 := by positivity
  have hr : 0 < θ*r/16 := hlow.trans hs.clear
  obtain ⟨H,L,hH,hL,hrun⟩ := compress hc ha hlow ht hs.small (hr.trans hh) hr hh
    hs.width hs.height
  obtain ⟨W,hW,_,hi⟩ := pair B hw hb.compact hb.inside hH hL ha (by positivity) (by linarith [hs.clear])
    (by linarith) (squeezeTime_pos ht hs.small) he.unit (by linarith [he.wall])
  refine ⟨W,⟨H,L,hW⟩,margin hi (by linarith [he.wall,he.pos]) he.unit.2,?_⟩
  intro i t ht' z hz k
  have hk : l*θ^7/4 ≤ (z+turn k).2 := by
    simp only [Prod.snd_add,turn,add_zero]
    linarith [hz.2.1]
  apply (hW.run i ht' hk).robust (by linarith [he.wall]) he.unit.2
  rintro y ⟨hy,hother⟩ p herror
  have hw := B.eqW i (hb.inside ht')
  constructor
  · intro hi
    have hyg := hrun ε he.pos (by linarith [he.wall]) (by linarith [he.disc])
      he.width z hz k y (hy (hw.mpr hi))
    exact (dist_triangle _ y _).trans (by linarith [he.disc])
  · intro hi
    have hdist := (dist_triangle p y _).trans (add_le_add herror (hother (mt hw.mp hi)).le)
    have hdepth := (abs_le.mp (coords hdist).2).2
    simp only [Prod.snd_add,turn,add_zero] at hdepth
    exact outward ht hp (B.out i t (hb.inside ht')) (by linarith [he.delta hs,hz.2.2])

theorem carry [Fintype J] [Fintype P] (hw : ∀ i, ∀ t ∈ B.U, ‖(B.w i t,t)‖ ≤ N)
    (h : B.Ready K a b d r M α)
    (ha : 2*c < Real.pi) (hs : PacketCut.Scale c l R a B.m d r M θ) (he : Fits c l r θ ε) :
    ∃ G, B.Second K c d θ ε G ∧ Margin B (θ*d/4) ε G ∧ B.Carried K a b d r M θ ε G := by
  have ht := hs.pos
  have hp := mul_pos ht h.dp
  have he' := he.smaller ht h.rp.2
  obtain ⟨H,L,q,hH,hL,_,hq,hm⟩ := tow h.dp h.slope h.rp (h.core B.j) h.core h.free
    ht hs.low (by linarith [hs.patch]) ha
  obtain ⟨G,hG,_,hv⟩ := pair B hw h.lev.compact h.lev.inside hH hL ha (by positivity) (by linarith [hs.low])
    le_rfl zero_lt_one he.unit (by linarith)
  refine ⟨G,⟨H,L,hG⟩,margin hv (by linarith [he.pos]) he.unit.2,?_⟩
  intro i hi t ht' k z hz
  have hr := mul_lt_mul_of_pos_left h.rp.2 ht
  have hk : θ*d/4 ≤ z.2 := by
    have h₁ := (abs_le.mp (coords hz).2).1
    simp only [Prod.snd_add,turn,add_zero,Prod.smul_snd,smul_eq_mul] at h₁
    linarith [mul_le_mul_of_nonneg_left (h.core i).2.1 ht.le]
  apply (hG.run i ht' hk).robust (by linarith) he.unit.2
  rintro y ⟨hy,_⟩ p herror
  have heq := (B.eqW i (h.lev.inside ht')).mpr hi
  have hy' := hm ε (by linarith [he.disc,he.pos]) i k z y hz (hy heq)
  have hy'' := (dist_triangle p y _).trans (add_le_add herror hy'.le)
  rw [add_comm ε] at hy''
  obtain ⟨hsel,hother⟩ := last_test ht h.dp h.dm h.rp.2 hs.low hs.high (by linarith)
    (h.bound i t ht').1.le (B.out i t (h.lev.inside ht')) hq (h.core i) hy''
  have hc : B.centre d a b i = B.centre d a b B.j ↔ B.C i := h.exactClass i B.j hi
  exact ⟨fun h' => hsel (hc.mpr h'), fun h' => hother (mt hc.mp h')⟩

end SingleControl.CollarWave.Edge
