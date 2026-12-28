module
public import SingleControl.PacketCutNonempty

/-! # Simultaneous robust selection with arbitrary repeated weights

The small parameters occur in the order θ, ε, lists, δ. Cut errors
may be as large as ε. The single tolerance δ covers all elementary
restarts and all probe legs, with a factor of two reserved for reversal.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut.Band
open Set Filter WavePacket WavePacket.Word
open scoped Topology

variable {J P : Type} [Fintype J] {c l R d : ℝ}

/-- One nonempty list and one cut, with no first translation and no
probes. TestOne.errors_iff identifies all surviving rectangles. -/
theorem robust_one (B : Band J P) (hu : ∀ i, B.W i → i = B.j)
    (hc : 0 < c) (ha : 2*c < Real.pi) (hl : 0 < l) (hR : 0 < R) :
    ∃ L H M : ℝ, L < B.t₀ ∧ B.t₀ < H ∧ 0 < M ∧
      let K := Icc L H
      Levels B.U K B.w B.j ∧ (∀ i, ∀ t ∈ K, ‖B.X i t‖ ≤ M) ∧
      ∀ᶠ θ : ℝ in 𝓝[>] 0, Scale c l R 1 B.m 1 (1/32) M θ ∧
        ∀ᶠ ε : ℝ in 𝓝[>] 0, Fits c l (1/32) θ ε ∧
          ∃ F, F ≠ [] ∧ B.First K c l θ ε 1 F ∧ B.One K c l R M θ ε F ∧
            B.BackFirst K l θ ε F ∧ B.DeepOne K θ ε F ∧
            ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ 2*δ < ε ∧ B.TestOne K c l R M θ ε δ F ∧
              B.TestFirst K l θ (2*δ) F ∧ B.OldOne K θ δ F ∧
              ∀ i, ∀ t ∈ K, ∀ z y, Reached (B.w i t,t) F (B.X i t) θ δ ε z y →
                dist y z ≤ 25 := by
  obtain ⟨L,H,M,hL,hH,hM,lev,hx,ht⟩ := B.one_cut hu hc ha hl hR
  refine ⟨L,H,M,hL,hH,hM,lev,hx,?_⟩
  filter_upwards [ht] with θ hθ
  obtain ⟨hs,he⟩ := hθ
  refine ⟨hs,?_⟩
  filter_upwards [he] with ε hε
  obtain ⟨he',F,hF,h₁,hb,hdeep⟩ := hε
  have hk : B.t₀ ∈ Icc L H := ⟨hL.le,hH.le⟩
  have hn : F ≠ [] := by
    rintro rfl
    obtain ⟨p,hp,h⟩ := h₁ B.j B.t₀ hk (0,l*θ^7)
      ⟨by simpa using hc.le,le_rfl,hs.thin.le⟩ 0
    have ht' := ((h p (by simpa using he'.pos.le)).1 rfl).1 0 (left_mem_Icc.mpr zero_le_one)
    rw [zero_smul,smul_zero,add_zero] at ht'
    have hv := (ht' p (by simpa using he'.pos.le)).1
    rw [route_unique hp (.nil (mem_univ _))] at hv
    simp only [turn,Prod.snd_add,add_zero] at hv
    linarith [hs.low,hs.clear]
  refine ⟨he',F,hn,hF,h₁,hb,hdeep,?_⟩
  have hw := h₁.tubes hb lev hl hs.pos he'.pos
  filter_upwards [hw,twice_eventually hw,hdeep.individual lev he'.pos] with δ hδ h₂ ho
  refine ⟨hδ.1,h₂.2.1,hδ.2.2.1,h₂.2.2.2,ho,?_⟩
  intro i t ht z y hy
  have hcut := first_strength (i := i) hs he' zero_lt_one (lev.inside ht)
    (by rw [one_smul]; linarith [mul_le_mul_of_nonneg_left (hx i t ht) hs.pos.le,hs.high])
  rw [one_smul] at hcut
  exact hy.bound hδ.1.le hs.pos hcut (h₂.2.2.2 i t ht)

variable [Fintype P]

/-- A single pair of nonempty lists. The certificates hold at every
angle and level in their stated domains, also in the absence of probes.
Use TestTwo.errors_iff with the forward certificate for fixed error laws. -/
theorem robust_two (B : Band J P) (hd : 0 < d) (hm : 10*d < B.m)
    {A : ℝ} (hA : 0 < A) (D : ℝ → P → ℝ) (hb : ∀ u, 0 < u → u < A → ∀ p, 0 < D u p)
    (hc : 0 < c) (ha : 2*c < Real.pi) (hl : 0 < l) (hR : 0 < R) :
    ∃ (a : ℝ) (b : P → ℝ) (r M α L H : ℝ), a < A ∧ (∀ p, b p < D a p) ∧
      L < B.t₀ ∧ B.t₀ < H ∧
      let K := Icc L H
      B.Ready K a b d r M α ∧
      ∀ᶠ θ : ℝ in 𝓝[>] 0, Scale c l R a B.m d r M θ ∧
        ∀ᶠ ε : ℝ in 𝓝[>] 0, Fits c l r θ ε ∧
          ∃ F G, F ≠ [] ∧ G ≠ [] ∧
            B.First K c l θ ε (θ*d) F ∧ B.Second K c d θ ε G ∧
            B.Two K a b c l R d M θ ε F G ∧ B.BackFirst K l θ ε F ∧
            B.Back K b d θ ε G ∧ B.DeepTwo K a b θ ε F G ∧
            ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ 2*δ < ε ∧ B.TestTwo K a b c l R d M θ ε δ F G ∧
              B.TestFirst K l θ (2*δ) F ∧ B.TestBack K b d θ (2*δ) G ∧
              B.OldTwo K a b θ δ F G ∧
              ∀ i, ∀ t ∈ K, ∀ z y, Both (B.w i t,t) F G (a • B.X i t) (Probe B.V b i t)
                (B.X i t) θ δ ε z y → dist y z ≤ 52 := by
  obtain ⟨a,b,r,M,α,L,H,ha',hb',hL,hH,h,ht⟩ := B.two_cuts hd hm hA D hb hc ha hl hR
  have hk : B.t₀ ∈ Icc L H := ⟨hL.le,hH.le⟩
  refine ⟨a,b,r,M,α,L,H,ha',hb',hL,hH,h,?_⟩
  filter_upwards [ht] with θ hθ
  obtain ⟨hs,he⟩ := hθ
  refine ⟨hs,?_⟩
  filter_upwards [he] with ε hε
  obtain ⟨he',F,G,hF,hG,h₁,h₂,hfg,hf,hg,hdeep⟩ := hε
  have hn := h₁.nonempty hk hc he'.pos hs
    (by linarith [mul_lt_mul_of_pos_left h.rp.2 hs.pos,mul_pos hs.pos hd])
  refine ⟨he',F,G,hn,h₂.nonempty hk h hs he'.pos,hF,hG,hfg,hf,hg,hdeep,?_⟩
  have hw := hfg.tubes hf hg h.lev hl hs.pos hd he'.pos
  filter_upwards [hw,twice_eventually hw,hdeep.individual h.lev he'.pos,
    small_linear (Fintype.card P) he'.pos] with δ hδ hδ' ho hn'
  obtain ⟨_,hs',_,hb₁,hb₂⟩ := hδ'
  have hb'' : (Fintype.card P : ℝ)*δ ≤ ε := by rw [mul_comm]; exact hn'.le
  exact ⟨hδ.1,hs',hδ.2.2.1,hb₁,hb₂,ho,
    fun _ _ ht _ _ => h.jump_bound hs he' hδ.1.le hb'' hb₁ hb₂ ht⟩

end SingleControl.PacketCut.Band
