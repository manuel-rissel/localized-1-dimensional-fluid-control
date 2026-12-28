module
public import SingleControl.PacketCutLive

/-! # The exact surviving class on every lifted rectangle -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut.Band
open WavePacket WavePacket.Word Set

variable {J P : Type} {B : Band J P} {K : Set ℝ} {F G : List (Leg B.U)}
    {a c l R d M θ ε t : ℝ} {i : J} {k : ℤ} {z y : Pt}
    {b : P → ℝ} {E : ℕ → Pt → Pt}

theorem One.necessary (h : B.One K c l R M θ ε F) (ht : t ∈ K)
    (hz : Box c (l*θ^7) (R*θ^5) z)
    (hy : Exit (B.w i t,t) F (B.X i t) θ ε (z + turn k) y) :
    i = B.j ∧ |y.2-1| ≤ θ*(M+1) := by
  obtain ⟨_,⟨hs,hl⟩,hn,hend⟩ := hy.test (h i t ht z hz k)
  have he : i = B.j := by_contra fun hne => hn (hl hne)
  exact ⟨he,(hs he).2 y hend⟩

theorem One.sufficient (h : B.One K c l R M θ ε F) (ht : t ∈ K)
    (hz : Box c (l*θ^7) (R*θ^5) z) (k : ℤ) (hi : i = B.j) (he : Errors ε E) :
    ∃ y, ExitWith (B.w i t,t) F (B.X i t) θ ε (l*θ^7/4/8) E 0 (z + turn k) y ∧
      |y.2-1| ≤ θ*(M+1) :=
  robust_exit he 0 ((h i t ht z hz k).map (fun _ hp => hp.1 hi))

theorem One.survival_iff (h : B.One K c l R M θ ε F) (ht : t ∈ K)
    (hz : Box c (l*θ^7) (R*θ^5) z) (i : J) (k : ℤ) (he : Errors ε E) :
    (∃ y, ExitWith (B.w i t,t) F (B.X i t) θ ε (l*θ^7/4/8) E 0 (z + turn k) y) ↔ i = B.j := by
  constructor
  · rintro ⟨_,hy⟩
    exact (h.necessary ht hz (hy.weak he)).1
  intro hi
  obtain ⟨y,hy,_⟩ := h.sufficient ht hz k hi he
  exact ⟨y,hy⟩

variable [Fintype P]

theorem Two.necessary (h : B.Two K a b c l R d M θ ε F G)
    (ht : t ∈ K) (hz : Box c (l*θ^7) (R*θ^5) z)
    (hy : Survives (B.w i t,t) F G (a • B.X i t) (Probe B.V b i t) (B.X i t)
      θ ε (z + turn k) y) :
    B.C i ∧ |y.2-1| ≤ θ*(M+d) := by
  obtain ⟨p,v,hp,hv,hend⟩ := hy
  obtain ⟨_,⟨hl,hs⟩,hn,hp'⟩ := hp.test (h i t ht z hz k)
  have hw : B.W i := by_contra fun hne => hn (hl hne)
  have hg := ((hs hw).2 p hp').2 v hv
  obtain ⟨_,⟨hsel,hlose⟩,hn',he⟩ := hend.test hg
  have hc : B.C i := by_contra fun hne => hn' (hlose hne)
  exact ⟨hc,(hsel hc).2 y he⟩

theorem Two.sufficient (h : B.Two K a b c l R d M θ ε F G)
    (ht : t ∈ K) (hz : Box c (l*θ^7) (R*θ^5) z) (k : ℤ) (hi : B.C i) (he : Errors ε E) :
    ∃ y, SurvivesWith (B.w i t,t) F G (a • B.X i t) (Probe B.V b i t) (B.X i t)
      θ ε (l*θ^7/4/8) d E (z + turn k) y ∧ |y.2-1| ≤ θ*(M+d) := by
  obtain ⟨p,hp,hq⟩ := h i t ht z hz k
  have hc := (hq _ (he 0 p)).2 hi.1
  have hv := hc.2 _ (he 1 _)
  have hg := hv.2 _ (he 2 _)
  obtain ⟨y,hy,hy'⟩ := robust_exit he 3 (hg.map (fun _ h' => h'.1 hi))
  exact ⟨y,⟨p,hp,hc.forget,⟨hv.1,fun _ _ => trivial⟩,hy⟩,hy'⟩

theorem Two.survival_iff (h : B.Two K a b c l R d M θ ε F G)
    (hθ : 0 < θ) (hd : 0 < d) (ht : t ∈ K)
    (hz : Box c (l*θ^7) (R*θ^5) z) (i : J) (k : ℤ) (he : Errors ε E) :
    (∃ y, SurvivesWith (B.w i t,t) F G (a • B.X i t) (Probe B.V b i t) (B.X i t)
      θ ε (l*θ^7/4/8) d E (z + turn k) y) ↔ B.C i := by
  constructor
  · rintro ⟨_,hy⟩
    exact (h.necessary ht hz (hy.weak he hθ hd)).1
  intro hi
  obtain ⟨y,hy,_⟩ := h.sufficient ht hz k hi he
  exact ⟨y,hy⟩

end SingleControl.PacketCut.Band
