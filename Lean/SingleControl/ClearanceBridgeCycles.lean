module
public import SingleControl.ClearanceBridge

/-! # A trace of the individual reversal pairs before a cut -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Playback
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

/-- One pair of consecutive nontrivial pieces with opposite total flux.
The separate primitive budgets strictly fit the prescribed tolerance. -/
inductive Cycles (η : ℝ) : ℝ → ℝ → (ℝ → ℝ) → Prop
  | idle (hη : 0 < η) (a : ℝ) : Cycles η a a 0
  | pair {a b d w e : ℝ} {α β : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b) (hbd : b < d) (hw : 0 < w)
      (he : e + e < η) (hin : Piece a b w e α) (hout : Piece b d (-w) e β) :
      Cycles η a d (α + β)
  | append {a b d : ℝ} {α γ : ℝ → ℝ} (h : Cycles η a b α) (h' : Cycles η b d γ) : Cycles η a d (α + γ)

theorem Cycles.ordered (h : Cycles η a b α) : a ≤ b := by
  induction h with
  | idle => exact le_rfl
  | pair _ hab hbd => exact (hab.trans hbd).le
  | append _ _ ih ih' => exact ih.trans ih'

/-- Every constituent cycle and every concatenation has zero net flux
and the very same strict bound on its primitive. -/
theorem Cycles.admissible (h : Cycles η a b α) (ha : 0 ≤ a) : Admissible b a η α := by
  induction h with
  | idle hη a => exact (silent Unit hη a _).valid ()
  | pair _ hab hbd _ he hin hout =>
    exact (hin.add hout ha hab.le hbd.le).balanced (add_neg_cancel _) he
  | append h h' ih ih' =>
    exact JointWall.append ha h.ordered h'.ordered (ih ha) (ih' (ha.trans h.ordered))

def Paired (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (a b η : ℝ) {K : Type} [TopologicalSpace K] (F : C(K,Drive Ω T)) (X : C(K,Scalar Ω)) :
    Set C(K,Scalar Ω) :=
  {Z | ∃ α, Cycles η a b α ∧
    ∀ k, Acts dom c Y φ a b (F k) α (recover dom (X k)) (Z k)}

variable {r s : ℝ} {U : C(K,Scalar Ω)}
theorem pair_step (hw : 0 < w) (hg : CopiesLeg dom c Y φ G w e) (hj : CopiesLeg dom c Y φ J (-w) e)
    (he : e+e < η) (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 < r) (hs : 0 < s)
    (ht : b+r+s ≤ T) (hx : U ∈ closure (Paired dom c Y φ a b η F X)) :
    ∃ V W : C(K,Scalar Ω), (∀ k, G b r (F k) (U k) (V k)) ∧
      (∀ k, J (b+r) s (F k) (V k) (W k)) ∧
      W ∈ closure (Paired dom c Y φ a (b+r+s) η F X) := by
  let A := Paired dom c Y φ a b η F X
  let B := {V | ∃ Q ∈ A, Takes dom c Y φ b (b+r) w e F Q V}
  have hb := ha.trans hab
  have hb' : b ≤ b+r := le_add_of_nonneg_right hr.le
  have hb'' : b+r ≤ b+r+s := le_add_of_nonneg_right hs.le
  obtain ⟨V,hV,hV'⟩ := hg.advance (B := B) hb hr (hb''.trans ht) hx
    (fun x h z h' => ⟨x,h,h'⟩)
  have step : ∀ x ∈ B, ∀ z, Takes dom c Y φ (b+r) (b+r+s) (-w) e F x z →
      z ∈ Paired dom c Y φ a (b+r+s) η F X := by
    rintro x ⟨q,⟨γ,hγ,hq⟩,α,hα,hx'⟩ z ⟨β,hβ,hz⟩
    have h := (hα.add hβ hb hb' hb'').balanced (add_neg_cancel w) he
    refine ⟨γ+(α+β),hγ.append (.pair hb (lt_add_of_pos_right _ hr)
      (lt_add_of_pos_right _ hs) hw he hα hβ),?_⟩
    exact fun k => (hq k).append (hγ.admissible ha) h hab (hb'.trans hb'')
      ((hx' k).join hα hβ hb' hb'' (hz k))
  obtain ⟨W,hW,hW'⟩ := hj.advance (hb.trans hb') hs ht hV' step
  exact ⟨V,W,hV,hW,hW'⟩

end SingleControl.ClearanceBridge.Playback
