module
public import SingleControl.PacketCutCarry
public import SingleControl.PacketCutDeep
import Mathlib.Tactic.Linarith

/-! # Robust selection with two outward translations -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut.Band
open WavePacket WavePacket.Word Set Filter
open scoped Topology

variable {J P : Type} [Fintype P] {B : Band J P} {K : Set ℝ}
    {a d r M α c l R θ ε : ℝ} {b : P → ℝ} {F G : List (Leg B.U)}

/-- The first word has its own backward test. -/
def BackFirst (B : Band J P) (K : Set ℝ) (l θ ε : ℝ) (F : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z : Pt, l*θ^7/4 ≤ z.2 →
    Robust (B.w i t,t) (inverse F) z (l*θ^7/4/8) ε (fun y => l*θ^7/4/8 < y.2)

/-- Each continuation is evaluated at the perturbed endpoint of the
preceding motion. After elimination there is no requirement to run
the remaining list from a point beyond the wall. -/
def Two (B : Band J P) (K : Set ℝ) (a : ℝ) (b : P → ℝ)
    (c l R d M θ ε : ℝ) (F G : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z, Box c (l*θ^7) (R*θ^5) z → ∀ k : ℤ,
    Robust (B.w i t,t) F (z + turn k) (l*θ^7/4/8) ε (fun p =>
      (¬ B.W i → Lost (a • B.X i t) p θ ε) ∧
      (B.W i → Cut (a • B.X i t) p θ (θ*d/2) ε (fun y =>
        Across (Probe B.V b i t) y θ (θ*d/2) ε (fun q =>
          Robust (B.w i t,t) G q (θ*d/4/8) ε (B.Final θ d M ε i t)))))

theorem Ready.combine (h : B.Ready K a b d r M α)
    (hs : Scale c l R a B.m d r M θ) (he : Fits c l r θ ε)
    (hf : B.Launched K a c l R r θ ε (θ*d) F) (hg : B.Carried K a b d r M θ ε G) :
    B.Two K a b c l R d M θ ε F G := by
  intro i t ht z hz k
  apply (hf i t ht z hz k).map
  rintro p ⟨hp,hlost⟩
  obtain ⟨hx,hv⟩ := h.small i ht
  refine ⟨hlost,fun hi => through hs.pos h.dp h.rp.2 hs.low
    (by linarith [he.disc,he.pos]) hx (fun v h' => hv v (Or.inl h')) (hp hi) ?_
    (hg i hi t ht k)⟩
  rw [probe_sum,centre,dist_add_left]
  exact (h.disc i t ht).le

/-- The same controls from unrestricted angles and arbitrarily large
depths, in both time orders, with errors at the interfaces. -/
def DeepTwo (B : Band J P) (K : Set ℝ) (a : ℝ) (b : P → ℝ)
    (θ ε : ℝ) (F G : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z x : Pt, 5 ≤ z.2 → dist x z ≤ ε →
    let X := B.X i t
    let L := Probe B.V b i t
    DeepRun (B.w i t,t) z ε
      [.word F,.shift θ [a • X],.shift θ L,.word G,.shift θ [X]] x ∧
    DeepRun (B.w i t,t) z ε
      [.shift θ [-X],.word (inverse G),.shift θ (undo L),.shift θ [-(a • X)],.word (inverse F)] x

theorem Ready.deep (h : B.Ready K a b d r M α)
    (hs : Scale c l R a B.m d r M θ) (he : Fits c l r θ ε)
    (hf : B.First K c l θ ε (θ*d) F) (hg : B.Second K c d θ ε G) :
    B.DeepTwo K a b θ ε F G := by
  obtain ⟨_,_,hF⟩ := hf
  obtain ⟨_,_,hG⟩ := hg
  intro i t ht z x hz hx
  obtain ⟨hi,hv⟩ := h.bound i t ht
  have hbudget := deep_budget hs.pos hs.low hs.high hi.le h.ap h.totalX (fun p => (h.bp p).le)
    ((Finset.sum_le_sum (s := Finset.univ) fun p _ =>
      mul_le_mul_of_nonneg_left (hv p).le (h.bp p).le).trans_lt h.totalV)
  have h₁ := mul_lt_mul_of_pos_left h.rp.2 hs.pos
  exact hF.deep_two hG (by linarith [hs.clear,hs.low]) (by linarith [hs.low])
    i ht he.fixed hs.pos hbudget hz hx

variable [Fintype J]

theorem Ready.realize (h : B.Ready K a b d r M α) (hc : 0 < c) (ha : 2*c < Real.pi)
    (hl : 0 < l) (hs : Scale c l R a B.m d r M θ) (he : Fits c l r θ ε) :
    ∃ F G, B.First K c l θ ε (θ*d) F ∧ B.Second K c d θ ε G ∧
      B.Launched K a c l R r θ ε (θ*d) F ∧ B.Carried K a b d r M θ ε G ∧
      B.Two K a b c l R d M θ ε F G ∧ B.BackFirst K l θ ε F ∧
      B.Back K b d θ ε G ∧ B.DeepTwo K a b θ ε F G := by
  have hm := mul_lt_mul_of_pos_left h.rp.2 hs.pos
  have hp := mul_pos hs.pos h.dp
  obtain ⟨F,hF,hf⟩ := launch h.lev hc ha hl h.ap hs he (h := θ*d)
    (by linarith) (by linarith [hs.low])
  obtain ⟨G,hG,hg⟩ := h.carry ha hs he
  exact ⟨F,G,hF,hG,hf,hg,h.combine hs he hf hg,
    fun i _ ht _ hz => hF.backward he i ht hz,hG.backward h hs he,h.deep hs he hF hG⟩

/-- The coefficients, disc radius, slope, error constant and band
are fixed before θ. The two lists work on the whole closed band. -/
theorem two_cuts (B : Band J P) (hd : 0 < d) (hm : 10*d < B.m)
    {A : ℝ} (hA : 0 < A) (D : ℝ → P → ℝ) (hb : ∀ u, 0 < u → u < A → ∀ p, 0 < D u p)
    (hc : 0 < c) (ha : 2*c < Real.pi) (hl : 0 < l) (hR : 0 < R) :
    ∃ (a : ℝ) (b : P → ℝ) (r M α L H : ℝ), a < A ∧ (∀ p, b p < D a p) ∧
      L < B.t₀ ∧ B.t₀ < H ∧
      let K := Icc L H
      B.Ready K a b d r M α ∧
      ∀ᶠ θ : ℝ in 𝓝[>] 0, Scale c l R a B.m d r M θ ∧
        ∀ᶠ ε : ℝ in 𝓝[>] 0, Fits c l r θ ε ∧
          ∃ F G, B.First K c l θ ε (θ*d) F ∧ B.Second K c d θ ε G ∧
            B.Launched K a c l R r θ ε (θ*d) F ∧ B.Carried K a b d r M θ ε G ∧
            B.Two K a b c l R d M θ ε F G ∧ B.BackFirst K l θ ε F ∧
            B.Back K b d θ ε G ∧ B.DeepTwo K a b θ ε F G := by
  obtain ⟨a,b,r,M,α,L,H,ha',hb',hL,hH,h⟩ := B.prepare hd hm hA D hb
  refine ⟨a,b,r,M,α,L,H,ha',hb',hL,hH,h,?_⟩
  filter_upwards [scales hc hl hR h.ap B.flux hd h.rp.1 h.mp] with θ hs
  refine ⟨hs,?_⟩
  filter_upwards [fits hc hl h.rp.1 hs.pos] with ε he
  exact ⟨he,h.realize hc ha hl hs he⟩

end SingleControl.PacketCut.Band
