module
public import SingleControl.PacketCutInterior

/-! # Every constructed word is nonempty -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set Filter WavePacket WavePacket.Word
open scoped Topology

theorem twice_eventually {Q : ℝ → Prop} (h : ∀ᶠ u : ℝ in 𝓝[>] 0, Q u) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, Q (2*u) := by
  obtain ⟨x,hx,hQ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT (half_pos hx)] with u hu
  exact hQ (show 2*u ∈ Ioc (0:ℝ) x from ⟨by linarith [hu.1],by linarith [hu.2]⟩)

namespace Band
variable {J P : Type} {B : Band J P} {K : Set ℝ} {F : List (Leg B.U)}
    {a c l R r θ ε d h M α : ℝ} {s : P → ℝ}

theorem Launched.nonempty (hf : B.Launched K a c l R r θ ε h F) (ht : B.t₀ ∈ K)
    (hc : 0 < c) (he : 0 < ε) (hs : Scale c l R a B.m d r M θ)
    (hh : θ*r/4 < h) : F ≠ [] := by
  rintro rfl
  have hz : Box c (l*θ^7) (R*θ^5) (0,l*θ^7) :=
    ⟨by simpa using hc.le,le_rfl,hs.thin.le⟩
  obtain ⟨p,hp,hh'⟩ := hf B.j B.t₀ ht _ hz 0
  have eq := route_unique hp (.nil (mem_univ _))
  have hd := (coords ((hh' p (by simpa using he.le)).1 rfl)).2
  rw [eq] at hd
  simp only [turn,Prod.snd_add,add_zero] at hd
  have ht' : 0 ≤ θ*r := by
    have hi := (abs_nonneg _).trans hd
    linarith
  linarith [(abs_le.mp hd).1,hs.clear]

theorem Carried.nonempty [Fintype P] (hg : B.Carried K a s d r M θ ε F)
    (ht : B.t₀ ∈ K) (hr : B.Ready K a s d r M α)
    (hs : Scale c l R a B.m d r M θ) (he : 0 < ε) : F ≠ [] := by
  rintro rfl
  let z := θ • B.centre d a s B.j + turn 0
  have ht' := hs.pos
  have hr' := hr.rp.1
  obtain ⟨p,hp,h⟩ := hg B.j rfl B.t₀ ht 0 z (by unfold z; rw [dist_self]; positivity)
  have eq : p = z := route_unique hp (.nil (mem_univ _))
  have hc : B.C B.j := ⟨rfl,rfl,fun _ => rfl⟩
  have test := (h p (by simpa using he.le)).1 hc
  have hd := test.1 0 (left_mem_Icc.mpr zero_le_one)
  rw [zero_smul,smul_zero,add_zero] at hd
  have hlow := (hd p (by simpa using he.le)).1
  rw [eq] at hlow
  simp only [z,turn,Prod.snd_add,add_zero,Prod.smul_snd,smul_eq_mul] at hlow
  linarith [hs.low,mul_le_mul_of_nonneg_left (hr.core B.j).2.2 ht'.le]

end Band
end SingleControl.PacketCut
