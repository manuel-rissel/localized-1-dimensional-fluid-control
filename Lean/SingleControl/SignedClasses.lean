module
public import SingleControl.SignedBranches
public import SingleControl.Branch

/-! # Nonzero classes on regular bands of a signed profile -/

@[expose] public noncomputable section
namespace SingleControl.Inlet
open Set Filter Planar.ArcControl LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {t : ℝ}
  {φ Y : ℝ → ℝ} {P : Type} {V : P → ℝ → ℝ × ℝ}

/-- At a positive regular level one nonzero weight is isolated from all
the others. The other weights need not be distinct. -/
def HeightTest (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ Regular p t ∧ ∃ i : Fibre p t, weight p φ i.val ≠ 0 ∧
    ∀ j : Fibre p t, i ≠ j → weight p φ i.val ≠ weight p φ j.val

theorem HeightTest.overlap (h : HeightTest p φ) : Overlap p φ := by
  obtain ⟨_,ht,_,i,hw,_⟩ := h
  exact ⟨_,positive_preimage p ht i.property,left_ne_zero_of_mul hw⟩

namespace Band
variable {B : Band p t} {i j : Fibre p t} {l r : ℝ} {L : Finset P}

/-- The probe family may be infinite. The list decides all its ties. -/
structure Selected (B : Band p t) (i : Fibre p t) (φ Y : ℝ → ℝ)
    (V : P → ℝ → ℝ × ℝ) (L : Finset P) (l r : ℝ) : Prop where
  nonempty : l < r
  inside : Ioo l r ⊆ Ioo B.low B.high
  live : ∀ s ∈ Ioo l r, B.signedWeight i φ s ≠ 0
  weights : ∀ k j, EqOn (B.signedWeight k φ) (B.signedWeight j φ) (Ioo l r) ∨
    ∀ s ∈ Ioo l r, B.signedWeight k φ s ≠ B.signedWeight j φ s
  complete : ∀ k j, ∀ s ∈ Ioo l r, B.SignedTied k j φ Y V L s →
    (∀ u ∈ Ioo l r, ∀ M : Finset P, B.SignedTied k j φ Y V M u) ∧
    ∃ e d : ℝ, B.SignedCopies k j φ Y V l r e d

theorem select_near (B : Band p t) (i : Fibre p t) (hφ : Continuous φ)
    (hY : ContinuousOn Y (Ioo 0 c.L)) (hV : ∀ k, ContinuousOn (V k) (Ioo 0 c.L))
    (hw : weight p φ i.val ≠ 0) {U : Set ℝ} (hu : U ∈ 𝓝 t) :
    ∃ l r : ℝ, ∃ L : Finset P, Ioo l r ⊆ U ∧ B.Selected i φ Y V L l r := by
  have h₀ := isOpen_Ioo.mem_nhds B.centre
  have hc := (B.signedWeight_continuous i hφ).continuousAt h₀
  have hn : B.signedWeight i φ t ≠ 0 := by rwa [signedWeight,B.start]
  obtain ⟨A,ha,ho,ht⟩ := mem_nhds_iff.mp
    (inter_mem hu (inter_mem h₀ (hc.eventually_ne hn)))
  obtain ⟨l,r,hl,hi,L,hs⟩ := B.signed_selection ho ⟨t,ht⟩
    (fun _ h => (ha h).2.1) hφ hY hV
  have h := hi.trans ha
  exact ⟨l,r,L,fun _ hx => (h hx).1,hl,fun _ hx => (h hx).2.1,
    fun _ hx => (h hx).2.2,fun k j => (hs k j).1,fun k j => (hs k j).2⟩

def Alone (B : Band p t) (i : Fibre p t) (φ Y : ℝ → ℝ)
    (V : P → ℝ → ℝ × ℝ) (L : Finset P) (l r : ℝ) : Prop :=
  ∀ j, ∀ s ∈ Ioo l r, B.SignedTied i j φ Y V L s → i = j

theorem Selected.or_copies (h : B.Selected i φ Y V L l r) :
    B.Alone i φ Y V L l r ∨ ∃ j, i ≠ j ∧
      (∀ u ∈ Ioo l r, ∀ M : Finset P, B.SignedTied i j φ Y V M u) ∧
      ∃ e d : ℝ, B.SignedCopies i j φ Y V l r e d := by
  by_cases ha : B.Alone i φ Y V L l r
  · exact .inl ha
  unfold Alone at ha
  push Not at ha
  obtain ⟨j,s,hs,ht,hn⟩ := ha
  exact .inr ⟨j,hn,h.complete i j s hs ht⟩

end Band

theorem select_signed (hφ : Trace c φ) (ho : Overlap p φ)
    (hY : ContinuousOn Y (Ioo 0 c.L)) (hV : ∀ k, ContinuousOn (V k) (Ioo 0 c.L)) :
    ∃ t : ℝ, ∃ B : Band p t, ∃ i, ∃ L, ∃ l r, B.Selected i φ Y V L l r := by
  obtain ⟨y,hy,hne,hp,hr,_⟩ := regular_level p hφ ho
  obtain ⟨B⟩ := regular_band p hp hr
  let i : Fibre p (p.u y) := ⟨y,rfl⟩
  have hd := hr y rfl
  obtain ⟨l,r,L,_,h⟩ := B.select_near i hφ.smooth.continuous hY hV
    (mul_ne_zero (mul_ne_zero hne hd) (abs_ne_zero.mpr hd)) univ_mem
  exact ⟨_,B,i,L,l,r,h⟩

theorem HeightTest.select (h : HeightTest p φ) (hφ : Trace c φ)
    (hY : ContinuousOn Y (Ioo 0 c.L)) (hV : ∀ k, ContinuousOn (V k) (Ioo 0 c.L)) :
    ∃ t : ℝ, ∃ B : Band p t, ∃ i, ∃ L, ∃ l r, B.Selected i φ Y V L l r ∧
      B.Alone i φ Y V L l r := by
  obtain ⟨t,ht,hr,i,hw,hh⟩ := h
  obtain ⟨B⟩ := regular_band p ht hr
  let _ : Fintype (Fibre p t) := (finite_level p ht hr).fintype
  have hc (j) := (B.signedWeight_continuous j hφ.smooth.continuous).continuousAt
    (isOpen_Ioo.mem_nhds B.centre)
  have hn : ∀ᶠ u in 𝓝 t, ∀ j, i ≠ j → B.signedWeight i φ u ≠ B.signedWeight j φ u := by
    refine eventually_all.mpr (fun j => ?_)
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h he)
    have hs : B.signedWeight i φ t ≠ B.signedWeight j φ t := by
      simpa only [Band.signedWeight,B.start] using hh j he
    exact (((hc i).sub (hc j)).eventually_ne (sub_ne_zero.mpr hs)).mono
      fun _ hu _ => sub_ne_zero.mp hu
  obtain ⟨l,r,L,hu,hs⟩ := B.select_near i hφ.smooth.continuous hY hV hw hn
  refine ⟨t,B,i,L,l,r,hs,fun j u h ht => ?_⟩
  exact by_contra fun hij => hu h j hij ht.1

end SingleControl.Inlet
