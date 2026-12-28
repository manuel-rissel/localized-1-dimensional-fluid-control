module
public import SingleControl.ClearanceBridgeList

/-! # Clearance and directional transport on physical data -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

variable {P : List (Leg dom p Y I)} {B : K → ℝ → ℝ}

/-- The normal field and the geometry are available for every admissible
pair of densities. The same harmonic lift works for every cut length. -/
theorem geometry (dom : Domain Ω Γ) (p : Densities c) :
    ∃ Y, ProfileLift p Y ∧ ∃ m : Cut.OutwardLift p Y,
      Cut.Clears m ∧ (∃ k, Signed.EndClear m k) ∧
      ∀ L > 0, IsCompact (Cut.initial m.flow (closure Ω) L) ∧
        m.flow.Φ L '' Cut.initial m.flow Ω L = Cut.finalSet m.flow Ω L ∧
        Cut.initial m.flow (closure Ω) L \ Cut.initial m.flow Ω L ⊆
          frontier Ω ∪ m.flow.Φ L ⁻¹' frontier Ω ∧
        volume (Cut.initial m.flow (closure Ω) L \ Cut.initial m.flow Ω L) = 0 := by
  obtain ⟨Y,hY⟩ := harmonic_lift dom p
  obtain ⟨m,_,hc,he⟩ := Signed.cleared_cut dom hY
  exact ⟨Y,hY,m,hc,he,fun L hL => ⟨Cut.compact _ dom.bounded hL.le,
    Cut.image _ _ _,exceptional dom hY m hL,exceptional_null dom hY m hL⟩⟩

theorem pull_formula (m : Cut.OutwardLift p Y) (L : ℝ) (P : List (Leg dom p Y I))
    (ha : v.active = Cut.finalSet m.flow Ω L)
    (hb : EqOn v.back (run P ∘ m.flow.Φ (-L)) (Cut.finalSet m.flow Ω L)) (u : Scalar Ω) :
    ⇑(v.operator dom.isOpen u) =ᵐ[volume.restrict Ω]
      (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
        (fun x => u (run P (m.flow.Φ (-L) x))) := by
  rw [Cut.image]
  refine (v.act_ae dom.isOpen u).trans (Eventually.of_forall fun x => ?_)
  unfold Cut.Passage.apply
  rw [ha]
  by_cases hx : x ∈ Cut.finalSet m.flow Ω L
  · rw [indicator_of_mem hx,indicator_of_mem hx,Function.comp_apply,hb hx]
    rfl
  rw [indicator_of_notMem hx,indicator_of_notMem hx]

variable [CompactSpace K] [T2Space K]

/-- The cleared finite transport theorem with compactly indexed incoming
data, body forces and preceding smooth controls. The list is fixed and
read from the cut backwards. Every leg uses its supplied Lipschitz
extension. The coefficient is common to all data and its primitive is
computed from the specified free-interval boundary. -/
theorem clear_strong (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hL : 0 < L) (hs : clear (Cut.initial m.flow (closure Ω) L) P)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (hε : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ Ioo a T ∧
      (∫ t in a..T, β t) = -L ∧
      (∀ t ∈ Icc a T, (∫ s in a..t, β s) ∈ Icc (-L-η) η) ∧
      ∃ V Z W : C(K,Scalar Ω),
        Response dom p I.φ ν T X F B V ∧
        Response dom p I.φ ν T X F (fun k => B k + β) Z ∧
        ∀ k, (⇑(W k) =ᵐ[volume.restrict Ω] (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
          (fun x => V k (run P (m.flow.Φ (-L) x)))) ∧ ‖Z k - W k‖ < ε := by
  obtain ⟨v,hv,hw,h⟩ := after_cut hY m hL hs
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := Short.viscosity h hY I.trace I.nonzero hν ha ht hη hε X F hB
  let W : C(K,Scalar Ω) := ⟨fun k => v.operator dom.isOpen (V k),
    (v.operator dom.isOpen).continuous.comp V.continuous⟩
  exact ⟨β,hβ.piece.smooth,hβ.piece.compact,hβ.piece.support,(totals hβ ha).1,
    (totals hβ ha).2,V,Z,W,hV,hZ,fun k => ⟨pull_formula m L P hv hw _,hc k⟩⟩

end SingleControl.ClearanceBridge
