module
public import SingleControl.PacketCutBand
public import SingleControl.PacketCutCompile
public import SingleControl.PacketCutCompress
public import SingleControl.PacketCutSepScale
public import SingleControl.PacketCutBridge
import Mathlib.Tactic.Linarith

/-! # First stage with either lift height -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open WavePacket WavePacket.Word Set Filter
open scoped Topology

variable {U : Set ℝ} {w z : Pt} {F : List (Leg U)} {γ ε : ℝ}

theorem Robust.map {P Q : Pt → Prop} (h : Robust w F z γ ε P) (f : ∀ q, P q → Q q) :
    Robust w F z γ ε Q := by
  obtain ⟨y,hy,hp⟩ := h
  exact ⟨y,hy,fun q hq => f q (hp q hq)⟩

/-- A single upper tolerance is enough for both the word error and
the additional position error. -/
structure Fits (c l r θ ε : ℝ) : Prop where
  pos : 0 < ε
  tiny : ε < θ^8
  fixed : ε < 1/32
  width : ε < c/4
  wall : ε < l*θ^7/64
  disc : ε < θ*r/256

variable {c l R a m d r M θ : ℝ}

theorem fits (hc : 0 < c) (hl : 0 < l) (hr : 0 < r) (ht : 0 < θ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Fits c l r θ ε := by
  have ev (x : ℝ) (hx : 0 < x) : ∀ᶠ u : ℝ in 𝓝[>] 0, u < x :=
    (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds
  filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin,
    ev (θ^8) (by positivity),ev (1/32) (by norm_num),ev (c/4) (by positivity),
    ev (l*θ^7/64) (by positivity),ev (θ*r/256) (by positivity)] with u hu ht' hf hw hl' hd
  exact ⟨hu,ht',hf,hw,hl',hd⟩

theorem Fits.unit (h : Fits c l r θ ε) : ε ∈ Ioo (0:ℝ) 1 :=
  ⟨h.pos,by linarith [h.fixed]⟩

theorem Fits.smaller (h : Fits c l r θ ε) (ht : 0 < θ) (hr : r < d/16) :
    ε < θ*d/256 := by linarith [h.disc,h.pos,mul_lt_mul_of_pos_left hr ht]

theorem Fits.delta (h : Fits c l r θ ε) (hs : Scale c l R a m d r M θ) :
    4*ε + R*θ^5 < a*θ*m := by linarith [h.wall,h.pos,hs.thin,hs.cut]

namespace Band
variable {J P : Type} {B : Band J P} {K : Set ℝ} {h : ℝ} {W : List (Leg B.U)}

def Launched (B : Band J P) (K : Set ℝ) (a c l R r θ ε h : ℝ) (W : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z, Box c (l*θ^7) (R*θ^5) z → ∀ k : ℤ,
    Robust (B.w i t,t) W (z + turn k) (l*θ^7/4/8) ε (fun p =>
      (B.W i → dist p ((0,h) + turn k) ≤ θ*r/8) ∧
      (¬ B.W i → Lost (a • B.X i t) p θ ε))

def First (B : Band J P) (K : Set ℝ) (c l θ ε h : ℝ) (W : List (Leg B.U)) : Prop :=
  ∃ H L, Pair K B.w B.j H L (2*c) (l*θ^7/4) (2*h) (l*θ^7/4) (squeezeTime θ) ε W

theorem First.backward (hF : B.First K c l θ ε h W) (he : Fits c l r θ ε)
    (i : J) {t : ℝ} (ht : t ∈ K) {z : Pt} (hz : l*θ^7/4 ≤ z.2) :
    Robust (B.w i t,t) (inverse W) z (l*θ^7/4/8) ε
      (fun y => l*θ^7/4/8 < y.2) := by
  obtain ⟨H,L,hp⟩ := hF
  obtain ⟨y,hy,_⟩ := hp.clear.2 i t ht z hz
  exact Passage.robust (P := fun y => l*θ^7/4/4 < y.2) ⟨y,hy,(route_end hy).1⟩
    (by linarith [he.wall,he.pos]) he.unit.2 fun _ h _ h' =>
      by linarith [(abs_le.mp (coords h').2).1,he.wall,he.pos]

theorem launch [Fintype J] (hb : Levels B.U K B.w B.j) (hc : 0 < c)
    (ha : 2*c < Real.pi) (hl : 0 < l) (hp : 0 < a)
    (hs : Scale c l R a B.m d r M θ) (he : Fits c l r θ ε)
    (hh : θ*r/16 < h) (hh' : h ≤ 1) :
    ∃ W, B.First K c l θ ε h W ∧ B.Launched K a c l R r θ ε h W := by
  have ht := hs.pos
  have hlow : 0 < l*θ^7 := by positivity
  have hr : 0 < θ*r/16 := hlow.trans hs.clear
  obtain ⟨H,L,hH,hL,hrun⟩ := compress hc ha hlow ht hs.small (hr.trans hh) hr hh
    hs.width hs.height
  obtain ⟨W,hW⟩ := hb.pair hH hL ha (by positivity) (by linarith [hs.clear])
    (by linarith) (squeezeTime_pos ht hs.small) he.unit (by linarith [he.wall])
  refine ⟨W,⟨H,L,hW⟩,?_⟩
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

end Band
end SingleControl.PacketCut
