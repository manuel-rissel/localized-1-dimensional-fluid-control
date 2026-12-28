module
public import SingleControl.PacketCutLaunch

/-! # Transport of only the selected tuple and the last outward test -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut.Band
open WavePacket WavePacket.Word Set

variable {J P : Type} {B : Band J P} {K : Set ℝ} {a d r M α c l R θ ε : ℝ}
    {b : P → ℝ} {G : List (Leg B.U)}

def Final (B : Band J P) (θ d M ε : ℝ) (i : J) (t : ℝ) (z : Pt) : Prop :=
  (B.C i → Cut (B.X i t) z θ (1/2) ε (fun p => |p.2-1| ≤ θ*(M+d))) ∧
  (¬ B.C i → Lost (B.X i t) z θ ε)

def Second (B : Band J P) (K : Set ℝ) (c d θ ε : ℝ) (G : List (Leg B.U)) : Prop :=
  ∃ H L, Pair K B.w B.j H L (2*c) (θ*d/4) 2 (θ*d/4) 1 ε G

variable [Fintype P]

def Carried (B : Band J P) (K : Set ℝ) (a : ℝ) (b : P → ℝ)
    (d r M θ ε : ℝ) (G : List (Leg B.U)) : Prop :=
  ∀ i, B.W i → ∀ t ∈ K, ∀ k : ℤ, ∀ z : Pt,
    dist z (θ • B.centre d a b i + turn k) ≤ θ*r/2 →
    Robust (B.w i t,t) G z (θ*d/4/8) ε (B.Final θ d M ε i t)

theorem Ready.carry [Fintype J] (h : B.Ready K a b d r M α)
    (ha : 2*c < Real.pi) (hs : Scale c l R a B.m d r M θ) (he : Fits c l r θ ε) :
    ∃ G, B.Second K c d θ ε G ∧ B.Carried K a b d r M θ ε G := by
  have ht := hs.pos
  have hp := mul_pos ht h.dp
  have he' := he.smaller ht h.rp.2
  obtain ⟨H,L,q,hH,hL,_,hq,hm⟩ := tow h.dp h.slope h.rp (h.core B.j) h.core h.free
    ht hs.low (by linarith [hs.patch]) ha
  obtain ⟨G,hG⟩ := h.lev.pair hH hL ha (by positivity) (by linarith [hs.low])
    le_rfl zero_lt_one he.unit (by linarith)
  refine ⟨G,⟨H,L,hG⟩,?_⟩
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

/-- Reversing the actual second list and then the probes. The
entry threshold and both lower bounds are independent of r. -/
def Back (B : Band J P) (K : Set ℝ) (b : P → ℝ) (d θ ε : ℝ) (G : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z : Pt, θ*d/4 ≤ z.2 →
    Robust (B.w i t,t) (inverse G) z (θ*d/4/8) ε (fun y =>
      Across (undo (Probe B.V b i t)) y θ (θ*d/64) ε (fun q => θ*d/64 < q.2))

theorem Second.backward (hg : B.Second K c d θ ε G) (h : B.Ready K a b d r M α)
    (hs : Scale c l R a B.m d r M θ) (he : Fits c l r θ ε) :
    B.Back K b d θ ε G := by
  obtain ⟨_,_,hp⟩ := hg
  intro i t ht z hz
  exact probe_backward hs.pos h.dp hs.low (he.smaller hs.pos h.rp.2)
    (fun v hv => (h.small i ht).2 v (Or.inr hv)) hp.clear.2 i ht hz

end SingleControl.PacketCut.Band
