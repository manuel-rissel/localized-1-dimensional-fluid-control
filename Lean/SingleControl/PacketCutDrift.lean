module
public import SingleControl.PacketCutReturn

/-! # Uniform displacement of all survivors on the lift -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut.Band
open WavePacket WavePacket.Word Set

variable {J P : Type} {B : Band J P} {K : Set ℝ} {F G : List (Leg B.U)}
    {a c l R d M θ ε t r α : ℝ} {i : J} {z y : Pt} {b : P → ℝ}

theorem first_strength (hs : Scale c l R a B.m d r M θ) (he : Fits c l r θ ε)
    (ha : 0 < a) (ht : t ∈ B.U) (hx : θ*‖a • B.X i t‖ ≤ 1) :
    StrongCut (a • B.X i t) θ (l*θ^7/4) ε := by
  refine ⟨?_,by linarith [he.fixed]⟩
  rw [Prod.smul_snd,Prod.smul_snd,smul_eq_mul,smul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left (B.out i t ht) (mul_pos ha hs.pos).le
  linarith only [hh,he.pos,he.delta hs,hs.thin,he.wall]

theorem displacement_one (hb : B.BackFirst K l θ ε F)
    (lev : Levels B.U K B.w B.j) (hx : ∀ i, ∀ t ∈ K, ‖B.X i t‖ ≤ M)
    (hs : Scale c l R 1 B.m 1 (1/32) M θ) (he : Fits c l (1/32) θ ε)
    (ht : t ∈ K) (hy : Exit (B.w i t,t) F (B.X i t) θ ε z y) :
    dist y z ≤ 26 := by
  have hc := first_strength (i := i) hs he zero_lt_one (lev.inside ht)
    (by rw [one_smul]; linarith [mul_le_mul_of_nonneg_left (hx i t ht) hs.pos.le,hs.high])
  rw [one_smul] at hc
  exact (hy.bound hs.pos he.unit.2 hc (hb i t ht)).1

variable [Fintype P]

theorem Ready.strength (h : B.Ready K a b d r M α) (hs : Scale c l R a B.m d r M θ)
    (he : Fits c l r θ ε) (i : J) (ht : t ∈ K) :
    StrongCut (a • B.X i t) θ (l*θ^7/4) ε ∧ StrongCut (B.X i t) θ (θ*d/4) ε := by
  have hh := mul_le_mul_of_nonneg_left (h.small i ht).1 hs.pos.le
  refine ⟨first_strength hs he h.ap (h.lev.inside ht) (by linarith [hs.low]),?_,?_⟩
  · rw [Prod.smul_snd,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (B.out i t (h.lev.inside ht)) hs.pos.le,
      mul_lt_mul_of_pos_left h.dm hs.pos,he.smaller hs.pos h.rp.2,mul_pos hs.pos h.dp]
  · linarith [mul_lt_mul_of_pos_left (h.bound i t ht).1 hs.pos,hs.high,he.fixed]

/-- No box condition is used. Even if only the two exit depths are
known to be nonnegative, the inverse tests cover the original starts. -/
theorem Ready.displacement (h : B.Ready K a b d r M α)
    (hs : Scale c l R a B.m d r M θ) (he : Fits c l r θ ε)
    (hf : B.BackFirst K l θ ε F) (hg : B.Back K b d θ ε G) (ht : t ∈ K)
    (hy : Survives (B.w i t,t) F G (a • B.X i t) (Probe B.V b i t) (B.X i t) θ ε z y) :
    dist y z ≤ 54 := by
  obtain ⟨p,v,hp,hv,hend⟩ := hy
  obtain ⟨hc,hc'⟩ := h.strength hs he i ht
  have h₀ := (hp.bound hs.pos he.unit.2 hc (hf i t ht)).1
  have h₁ := (hend.bound hs.pos he.unit.2 hc' (hg i t ht)).1
  have hh := (h.small i ht).2 (Probe B.V b i t).sum (Or.inl (Or.inl rfl))
  have h₂ : dist v p ≤ 2 :=
    (shift_dist hs.pos hv).trans (by linarith [mul_lt_mul_of_pos_left hh hs.pos,hs.low,he.fixed])
  exact (dist_triangle4 y v p z).trans (by linarith)

end SingleControl.PacketCut.Band
