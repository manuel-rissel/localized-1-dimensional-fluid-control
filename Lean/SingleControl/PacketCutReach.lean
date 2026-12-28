module
public import SingleControl.PacketCutJumps

/-! # Selection and global displacement allowing errors on every leg -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open WavePacket WavePacket.Word Set

variable {U : Set ℝ} {b X Y z y : Pt} {F G : List (Leg U)} {θ δ ε κ : ℝ}
    {L : List Pt} {P : Pt → Prop}

/-- Only the end depth is tested. Each elementary leg has its own
two endpoint errors. -/
def Reached (b : Pt) (F : List (Leg U)) (X : Pt) (θ δ ε : ℝ) (z y : Pt) : Prop :=
  ∃ p, Jumps b δ F z p ∧ dist y (p + θ • X) ≤ ε ∧ 0 ≤ y.2

def Both (b : Pt) (F G : List (Leg U)) (X : Pt) (L : List Pt) (Y : Pt)
    (θ δ ε : ℝ) (z y : Pt) : Prop :=
  ∃ p H, Reached b F X θ δ ε z p ∧ ProbeErrors θ δ L H ∧
    Reached b G Y θ δ ε (p + probeEnd H) y

theorem Reached.check (h : Reached b F X θ δ ε z y) (hd : 0 ≤ δ)
    (ht : LegTest b F z κ (2*δ) P) :
    ∃ p, P p ∧ ¬ Lost X p θ ε ∧ dist y (p + θ • X) ≤ ε := by
  obtain ⟨p,hp,he,hy⟩ := h
  exact ⟨p,(ht.any_jumps hd hp).1,fun h => hy.not_gt (h y he),he⟩

theorem Reached.bound (h : Reached b F X θ δ ε z y) (hd : 0 ≤ δ) (ht : 0 < θ)
    (hc : StrongCut X θ κ ε)
    (hb : ∀ p : Pt, κ ≤ p.2 → LegTest b (inverse F) p (κ/8) (2*δ) P) :
    dist y z ≤ 25 := by
  obtain ⟨p,hp,he,hy⟩ := h
  have hk := pre_cut hc hy (p := p) (by rw [dist_self]; exact dist_nonneg.trans he) he
  have hh := ((hb p hk).any_jumps hd hp.reverse).2.2
  exact (dist_triangle y p z).trans (by linarith [(shift_dist ht he).trans hc.2,dist_comm z p])

theorem ProbeErrors.weaken {H : List (ℝ → Pt)} (h : ProbeErrors θ δ L H) (hl : δ ≤ ε) :
    ProbeErrors θ ε L H := by
  unfold ProbeErrors at *
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (fun t ht => (h t ht).trans hl) ih

namespace Band
variable {J I : Type} {B : Band J I} {K : Set ℝ} {W V : List (Leg B.U)}
    {a c l R d M t r α : ℝ} {s : I → ℝ} {i : J} {k : ℤ}

theorem TestOne.check (h : B.TestOne K c l R M θ ε (2*δ) W) (hd : 0 ≤ δ)
    (ht : t ∈ K) (hz : Box c (l*θ^7) (R*θ^5) z)
    (hy : Reached (B.w i t,t) W (B.X i t) θ δ ε (z + turn k) y) :
    i = B.j ∧ |y.2-1| ≤ θ*(M+1) := by
  obtain ⟨_,⟨hs,hl⟩,hn,hend⟩ := hy.check hd (h i t ht z hz k)
  have he : i = B.j := by_contra fun hne => hn (hl hne)
  exact ⟨he,(hs he).2 y hend⟩

variable [Fintype I]

theorem TestTwo.check (h : B.TestTwo K a s c l R d M θ ε (2*δ) W V) (hd : 0 ≤ δ)
    (ht : t ∈ K) (hz : Box c (l*θ^7) (R*θ^5) z)
    (hy : Both (B.w i t,t) W V (a • B.X i t) (Probe B.V s i t) (B.X i t)
      θ δ ε (z + turn k) y) :
    B.C i ∧ |y.2-1| ≤ θ*(M+d) := by
  obtain ⟨p,H,hp,hv,hend⟩ := hy
  obtain ⟨_,⟨hl,hs⟩,hn,hp'⟩ := hp.check hd (h i t ht z hz k)
  have hw : B.W i := by_contra fun hne => hn (hl hne)
  have hg := (((hs hw).2 p hp') H (hv.weaken (by linarith))).2
  obtain ⟨_,⟨hsel,hlose⟩,hn',he⟩ := hend.check hd hg
  have hc : B.C i := by_contra fun hne => hn' (hlose hne)
  exact ⟨hc,(hsel hc).2 y he⟩

theorem Ready.jump_bound (h : B.Ready K a s d r M α) (hs : Scale c l R a B.m d r M θ)
    (he : Fits c l r θ ε) (hd : 0 ≤ δ) (he' : (Fintype.card I : ℝ)*δ ≤ ε)
    (hf : B.TestFirst K l θ (2*δ) W) (hg : B.TestBack K s d θ (2*δ) V)
    (ht : t ∈ K) (hy : Both (B.w i t,t) W V (a • B.X i t) (Probe B.V s i t)
      (B.X i t) θ δ ε z y) :
    dist y z ≤ 52 := by
  obtain ⟨p,H,hp,hv,hend⟩ := hy
  obtain ⟨hc,hc'⟩ := h.strength hs he i ht
  have h₀ := hp.bound hd hs.pos hc (hf i t ht)
  have h₁ := hend.bound hd hs.pos hc' (hg i t ht)
  have hh := (h.small i ht).2 (Probe B.V s i t).sum (Or.inl (Or.inl rfl))
  have hv' := hv.endpoint
  rw [← List.Forall₂.length_eq hv,(probe_length _ _ _ _).1] at hv'
  have h₂ : dist (p + probeEnd H) p ≤ 2 :=
    (shift_dist (ε := ε) (z := p) (y := p + probeEnd H) (v := (Probe B.V s i t).sum)
      hs.pos (by rw [dist_add_left]; exact hv'.trans he')).trans
        (by linarith [mul_lt_mul_of_pos_left hh hs.pos,hs.low,he.fixed])
  exact (dist_triangle4 y (p + probeEnd H) p z).trans (by linarith)

end Band
end SingleControl.PacketCut
