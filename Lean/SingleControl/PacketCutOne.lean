module
public import SingleControl.PacketCutTwo

/-! # One cut with no probe motion when the weight is unique -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut.Band
open Set WavePacket WavePacket.Word Filter
open scoped Topology

variable {J P : Type} {B : Band J P} {K : Set ℝ} {c l R M θ ε : ℝ}

/-- No first outward translation or probe occurs. The sole outward
translation has coefficient one. -/
def One (B : Band J P) (K : Set ℝ) (c l R M θ ε : ℝ) (F : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z, Box c (l*θ^7) (R*θ^5) z → ∀ k : ℤ,
    Robust (B.w i t,t) F (z + turn k) (l*θ^7/4/8) ε (fun p =>
      (i = B.j → Cut (B.X i t) p θ (1/2) ε (fun q => |q.2-1| ≤ θ*(M+1))) ∧
      (i ≠ B.j → Lost (B.X i t) p θ ε))

def DeepOne (B : Band J P) (K : Set ℝ) (θ ε : ℝ) (F : List (Leg B.U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z x : Pt, 5 ≤ z.2 → dist x z ≤ ε →
    DeepRun (B.w i t,t) z ε [.word F,.shift θ [B.X i t]] x ∧
    DeepRun (B.w i t,t) z ε [.shift θ [-(B.X i t)],.word (inverse F)] x

theorem unique_class (hu : ∀ i, B.W i → i = B.j) (i : J) :
    (B.W i ↔ i = B.j) ∧ (B.C i ↔ i = B.j) :=
  ⟨⟨hu i,by rintro rfl; exact rfl⟩,⟨fun h => hu i h.1,by rintro rfl; exact ⟨rfl,rfl,fun _ => rfl⟩⟩⟩

theorem sole [Fintype J] (hu : ∀ i, B.W i → i = B.j) (hb : Levels B.U K B.w B.j)
    (hx : ∀ i, ∀ t ∈ K, ‖B.X i t‖ ≤ M) (hc : 0 < c) (ha : 2*c < Real.pi) (hl : 0 < l)
    (hs : Scale c l R 1 B.m 1 (1/32) M θ) (he : Fits c l (1/32) θ ε) :
    ∃ F, B.First K c l θ ε 1 F ∧ B.One K c l R M θ ε F ∧
      B.BackFirst K l θ ε F ∧ B.DeepOne K θ ε F := by
  obtain ⟨F,hF,hf⟩ := launch hb hc ha hl zero_lt_one hs he (h := 1)
    (by linarith [hs.low]) le_rfl
  refine ⟨F,hF,?_,fun i _ ht _ hz => hF.backward he i ht hz,?_⟩
  · intro i t ht z hz k
    apply (hf i t ht z hz k).map
    rintro p ⟨hsel,hlose⟩
    constructor
    · intro h
      have hh := (coords (hsel ((unique_class hu i).1.mpr h))).2
      simp only [Prod.snd_add,turn,add_zero] at hh
      exact finish hs.pos hs.low hs.high (by linarith [he.disc,hs.pos]) (hx i t ht)
        (by linarith [hs.pos])
    · intro h
      simpa only [one_smul] using hlose (mt (hu i) h)
  · obtain ⟨_,_,hp⟩ := hF
    intro i t ht z x hz hx'
    have hm := mul_le_mul_of_nonneg_left (hx i t ht) hs.pos.le
    exact hp.deep_one (by linarith [hs.clear,hs.low]) i ht he.fixed hs.pos
      (by linarith [hs.high]) hz hx'

/-- The probe type need not even be finite in the one-cut case. -/
theorem one_cut [Fintype J] (B : Band J P) (hu : ∀ i, B.W i → i = B.j)
    (hc : 0 < c) (ha : 2*c < Real.pi) (hl : 0 < l) (hR : 0 < R) :
    ∃ L H M : ℝ, L < B.t₀ ∧ B.t₀ < H ∧ 0 < M ∧
      let K := Icc L H
      Levels B.U K B.w B.j ∧ (∀ i, ∀ t ∈ K, ‖B.X i t‖ ≤ M) ∧
      ∀ᶠ θ : ℝ in 𝓝[>] 0, Scale c l R 1 B.m 1 (1/32) M θ ∧
        ∀ᶠ ε : ℝ in 𝓝[>] 0, Fits c l (1/32) θ ε ∧
          ∃ F, B.First K c l θ ε 1 F ∧ B.One K c l R M θ ε F ∧
            B.BackFirst K l θ ε F ∧ B.DeepOne K θ ε F := by
  obtain ⟨L,H,hL,hH,hK⟩ := closed_subband (eventually_mem_set.mpr (B.op.mem_nhds B.mem))
  have hs : Icc L H ⊆ B.U := fun _ ht => hK _ ht
  have hk : IsCompact (⋃ i, B.X i '' Icc L H) :=
    isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn ((B.conX i).mono hs)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  have hm : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  have hx : ∀ i, ∀ t ∈ Icc L H, ‖B.X i t‖ ≤ max M 1 :=
    fun i t ht => (hM _ (mem_iUnion.mpr ⟨i,t,ht,rfl⟩)).trans (le_max_left _ _)
  have hb := B.levels isCompact_Icc hs
  refine ⟨L,H,_,hL,hH,hm,hb,hx,?_⟩
  have hr : 0 < (1:ℝ)/32 := by norm_num
  filter_upwards [scales hc hl hR zero_lt_one B.flux zero_lt_one hr hm] with θ hθ
  refine ⟨hθ,?_⟩
  filter_upwards [fits hc hl hr hθ.pos] with ε he
  exact ⟨he,sole hu hb hx hc ha hl hθ he⟩

end SingleControl.PacketCut.Band
