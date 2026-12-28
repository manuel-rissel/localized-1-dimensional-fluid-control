module
public import SingleControl.SignedRealizationFamily

/-! # A single cut for all branches of a common weight -/

@[expose] public noncomputable section
namespace SingleControl.TraceTransport
open Set Filter Topology LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

open CollarWave WavePacket WavePacket.Word PacketCut

variable {J P : Type} {B : PacketCut.Band J P} {K : Set ℝ} {c l R M θ ε N : ℝ}

/-- All branches of the distinguished weight survive the one outward cut.
Several branches may have that weight. No probes are used. -/
def One (B : PacketCut.Band J P) (K : Set ℝ) (c l R M θ ε : ℝ) (F : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z, Box c (l*θ^7) (R*θ^5) z → ∀ k : ℤ,
    Robust (B.w i t,t) F (z + Word.turn k) (l*θ^7/4/8) ε (fun p =>
      (B.W i → Cut (B.X i t) p θ (1/2) ε (fun q => |q.2-1| ≤ θ*(M+1))) ∧
      (¬ B.W i → Lost (B.X i t) p θ ε))

theorem launch [Fintype J] (hw : ∀ i, ∀ t ∈ B.U, ‖(B.w i t,t)‖ ≤ N)
    (hb : Levels B.U K B.w B.j) (hx : ∀ i, ∀ t ∈ K, ‖B.X i t‖ ≤ M)
    (hc : 0 < c) (ha : 2*c < Real.pi) (hl : 0 < l)
    (hs : PacketCut.Scale c l R 1 B.m 1 (1/32) M θ) (he : Fits c l (1/32) θ ε) :
    ∃ F, One B K c l R M θ ε F ∧ Edge.Margin B (l*θ^7/4) ε F := by
  obtain ⟨F,_,hi,hf⟩ := Edge.launch hw hb hc ha hl zero_lt_one hs he (h := 1)
    (by linarith [hs.low]) le_rfl
  refine ⟨F,?_,hi⟩
  intro i t ht z hz k
  apply (hf i t ht z hz k).map
  rintro p ⟨hsel,hlose⟩
  constructor
  · intro h
    have hh := (coords (hsel h)).2
    simp only [Prod.snd_add,Word.turn,add_zero] at hh
    exact finish hs.pos hs.low hs.high (by linarith [he.disc,hs.pos]) (hx i t ht)
      (by linarith [hs.pos])
  · simpa only [one_smul] using hlose

theorem one_cut [Fintype J] (B : PacketCut.Band J P)
    (hw : ∀ i, ∀ t ∈ B.U, ‖(B.w i t,t)‖ ≤ N)
    (hc : 0 < c) (ha : 2*c < Real.pi) (hl : 0 < l) (hR : 0 < R) :
    ∃ L H M : ℝ, L < B.t₀ ∧ B.t₀ < H ∧ 0 < M ∧
      let K := Icc L H
      Levels B.U K B.w B.j ∧
      ∀ᶠ θ : ℝ in 𝓝[>] 0, PacketCut.Scale c l R 1 B.m 1 (1/32) M θ ∧
        ∀ᶠ ε : ℝ in 𝓝[>] 0, Fits c l (1/32) θ ε ∧
          ∃ F, One B K c l R M θ ε F ∧ Edge.Margin B (l*θ^7/4) ε F := by
  obtain ⟨L,H,hL,hH,hK⟩ := closed_subband (eventually_mem_set.mpr (B.op.mem_nhds B.mem))
  have hsub : Icc L H ⊆ B.U := fun _ ht => hK _ ht
  have hk : IsCompact (⋃ i, B.X i '' Icc L H) :=
    isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn ((B.conX i).mono hsub)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  have hm : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  have hx : ∀ i, ∀ t ∈ Icc L H, ‖B.X i t‖ ≤ max M 1 :=
    fun i t ht => (hM _ (mem_iUnion.mpr ⟨i,t,ht,rfl⟩)).trans (le_max_left _ _)
  have hb := B.levels isCompact_Icc hsub
  refine ⟨L,H,_,hL,hH,hm,hb,?_⟩
  have hr : 0 < (1:ℝ)/32 := by norm_num
  filter_upwards [scales hc hl hR zero_lt_one B.flux zero_lt_one hr hm] with θ hθ
  refine ⟨hθ,?_⟩
  filter_upwards [fits hc hl hr hθ.pos] with ε he
  exact ⟨he,launch hw hb hx hc ha hl hθ he⟩

end SingleControl.TraceTransport
