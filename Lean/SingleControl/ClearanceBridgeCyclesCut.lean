module
public import SingleControl.ClearanceBridgeCyclesTime

/-! # Adding the prescribed final transport to a balanced cycle list -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Playback
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

def Execute (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (Q : Scalar Ω →L[ℝ] Scalar Ω) (L : ℝ) : Prop :=
  ∀ {a d T η ε : ℝ}, 0 < a → 0 < d → a+d ≤ T → 0 < η → 0 < ε →
  ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)),
    ∃ r ∈ Ico 0 d, ∃ β, Execution a (a+r) L η β ∧
      ∃ Z : C(K,Scalar Ω), ∀ k, Acts dom c Y φ a (a+r) (F k) β
        (recover dom (X k)) (Z k) ∧ ‖Z k - Q (X k)‖ < ε

theorem combine (h : Link dom c Y φ l v)
    (hk : Short dom c Y φ (l.operator dom.isOpen) L) :
    Execute dom c Y φ (v.operator dom.isOpen) L := by
  intro a d T η ε ha hd ht hη he K _ _ _ X F
  obtain ⟨r,hr,α,hα,U,hU⟩ := h T a (d/2) (η/2) (ε/2) ha (half_pos hd)
    (by linarith only [ht,hd]) (half_pos hη) (half_pos he) K X F
  have har := add_pos_of_pos_of_nonneg ha hr.1
  obtain ⟨s,hs,β,hβ,Z,hZ⟩ := hk har (half_pos hd) (by linarith only [hr.2,ht] : a+r+d/2 ≤ T)
    (half_pos hη) (half_pos he) U F
  have h₁ := le_add_of_nonneg_right (a := a) hr.1
  have h₂ := le_add_of_nonneg_right (a := a+r) hs.1
  refine ⟨r+s,⟨add_nonneg hr.1 hs.1,by linarith only [hr.2,hs.2]⟩,
    α+β,by
      rw [← add_assoc]
      exact ⟨prepend (hα.admissible ha.le) hβ ha.le h₁ h₂,
        a,a+r,le_rfl,h₁,h₂,α,β,hα,hβ,rfl⟩,Z,?_⟩
  intro k
  rw [← add_assoc]
  exact ⟨(hU k).1.join (Piece.of_admissible (hα.admissible ha.le)) hβ.piece h₁ h₂ (hZ k).1,
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (hZ k).2 (hU k).2).trans_eq (add_halves ε))⟩

variable {P : List (Leg dom p Y I)}

theorem execute (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y) (hL : 0 < L)
    (hc : clear (Cut.initial m.flow (closure Ω) L) P) :
    ∃ v : Cut.Passage Ω, v.active = Cut.finalSet m.flow Ω L ∧
      EqOn v.back (run P ∘ m.flow.Φ (-L)) (Cut.finalSet m.flow Ω L) ∧
      Execute dom c Y I.φ (v.operator dom.isOpen) L := by
  obtain ⟨_,he,_⟩ := canonical_clear hY (Cut.initial_sub m.flow hL.le) hc
  have h := canonical_list hY (Cut.compact m.flow dom.bounded hL.le)
    (Cut.initial_sub m.flow hL.le) hc
  let l := Cut.last m.flow dom.isOpen L hL.le
  have hm : MapsTo l.back l.active (Cut.initial m.flow (closure Ω) L) :=
    fun _ hx => (Cut.accepted m.flow hL.le hx).1
  refine ⟨h.passage l hm,rfl,fun _ hx => he (hm hx),?_⟩
  exact combine (h.links l (h.passage l hm) hm rfl (fun _ _ => rfl))
    (outflow I hY (realization dom hY m) hL)

end SingleControl.ClearanceBridge.Playback
