module
public import SingleControl.TiedPattern
public import SingleControl.TiedCurvature

/-! # Signed harmonic tests from the actual single-trace packet theorem -/

@[expose] public noncomputable section
namespace SingleControl.Tied
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Rigidity SingleControl.Separate
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}

open SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reversal
open SingleControl.SignedRealization (Law)
variable {I : Law p} {Z : H Ω} {ι : Type} [Fintype ι]

open SingleControl.Inlet
open SingleControl.SignedRealization (tied mem_tied copies Stable copySign)
variable {t v : ℝ} {B : Band p t} {i : Fibre p t}
  {L : Finset (SignedRealization.Probe I)}

namespace ClassWindow
variable (C : ClassWindow dom Z B i L v)

variable {η ψ g : ℝ → ℝ}

/-- Divide only on compact subsets where the inlet velocity is positive.
The inverse is harmless on a zero neighbourhood outside the support. -/
theorem divide (p : Densities c) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hi : tsupport η ⊆ Ioo 0 c.L) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ tsupport η ∧
      ∀ s ∈ Ioo 0 c.L, p.u s ^ 2 * ψ s = η s := by
  let ψ (s : ℝ) := η s * (p.u s ^ 2)⁻¹
  have hp : tsupport ψ ⊆ tsupport η := tsupport_mul_subset_left
  refine ⟨ψ,contDiff_iff_contDiffAt.mpr ?_,hc.mul_right,hp,?_⟩
  · intro s
    by_cases hs : s ∈ tsupport η
    · exact hη.contDiffAt.mul ((p.smooth_u.contDiffAt.pow 2).inv
        (pow_ne_zero _ (p.in_pos _ (hi hs)).ne'))
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (show s ∉ tsupport ψ from fun h => hs (hp h)))
  intro s hs
  dsimp [ψ]
  rw [mul_left_comm,mul_inv_cancel₀ (pow_ne_zero 2 (p.in_pos _ hs).ne'),mul_one]

theorem copied (hp : tsupport ψ ⊆ Ioo C.x C.y) :
    Reflection.Copied B i I.φ (Separate.Y dom p) (SignedRealization.V dom p)
      L C.l C.r ψ (copies dom B L i v ψ) := by
  have h := hp.trans C.sub
  exact ⟨fun _ hu j => C.stable.values h j hu,fun _ => C.stable.off h⟩

theorem locate (hp : tsupport ψ ⊆ Ioo C.x C.y) {y : ℝ}
    (hy : copies dom B L i v ψ y ≠ 0) :
    ∃ j : ↥(tied dom B L i v), ∃ s ∈ tsupport ψ, C.e j*s+C.d j = y := by
  obtain ⟨k,hk,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hn := right_ne_zero_of_mul he
  obtain ⟨u,hu,rfl,_⟩ := C.stable.preimage hk (hp.trans C.sub) hn
  exact ⟨⟨k,hk⟩,B.a i u,(C.stable.offset hk hu).symm ▸ subset_tsupport _ hn,
    ((C.signed ⟨k,hk⟩).offset u hu).symm⟩

theorem localized (hc : HasCompactSupport ψ) (hp : tsupport ψ ⊆ Ioo C.x C.y) :
    tsupport (copies dom B L i v ψ) ⊆ Ioo 0 c.L := by
  have he : tsupport (copies dom B L i v ψ) ⊆ p.u ⁻¹' (p.u '' tsupport ψ) := by
    apply closure_minimal _ ((hc.image p.smooth_u.continuous).isClosed.preimage p.smooth_u.continuous)
    intro y hy
    obtain ⟨j,s,hs,rfl⟩ := C.locate hp hy
    exact ⟨_,hs,(C.pattern.f j _ (hp hs)).symm⟩
  intro y hy
  obtain ⟨s,hs,he⟩ := he hy
  exact positive_preimage p (p.in_pos s (C.pattern.first (hp hs))) he.symm

theorem lift_values (hp : tsupport ψ ⊆ Ioo C.x C.y)
    (hw : ∀ s ∈ Ioo 0 c.L, p.u s ^ 2 * ψ s = η s)
    {u : Switched.Stream} (hu : Weighted p (copies dom B L i v ψ) u) :
    C.pattern.Values η u := by
  constructor
  · intro j s hs
    rw [hu.2.1 _ (C.pattern.inside j s hs),C.pattern.f j s hs,← hw s (C.pattern.first hs)]
    have he : copies dom B L i v ψ (C.e j*s+C.d j) = C.e j * ψ s := by
      obtain ⟨w,h₀,rfl⟩ := C.sub hs
      have ht := (C.stable.fixed _ w h₀).mp (mem_tied.mp j.property)
      rw [← (C.signed j).offset w h₀,((C.copied hp).1 w h₀ j.val).1 ht]
      exact congrArg (· * ψ (B.a i w)) ((C.signed j).sign _ h₀)
    change p.u s ^ 2 * copies dom B L i v ψ (C.e j*s+C.d j) = C.e j * _
    rw [he,mul_left_comm]
  intro x hx hn
  by_cases h : x ∈ c.ξ '' Ioo 0 c.L
  · obtain ⟨y,hy,rfl⟩ := h
    rw [hu.2.1 _ hy]
    apply mul_eq_zero_of_right
    by_contra hne
    obtain ⟨j,s,hs,he⟩ := C.locate hp hne
    exact hn j _ (hp hs) (congrArg _ he)
  exact hu.2.2 x hx h

theorem prepared : C.pattern.Prepared Z := by
  intro η hη hc hi
  obtain ⟨ψ,hψ,hk,ht,hw⟩ := divide p hη hc (hi.trans C.pattern.first)
  have hp : tsupport ψ ⊆ Ioo C.x C.y := ht.trans hi
  have htr := C.stable.trace hψ (hp.trans C.sub)
  obtain ⟨u,hu⟩ := Signed.weighted_stream dom p htr
  exact ⟨u,C.lift_values hp hw hu,_,C.packet _ _ hψ hk (hp.trans C.sub) (C.copied hp),
    htr,hu,C.localized hk hp⟩

end ClassWindow
end SingleControl.Tied
