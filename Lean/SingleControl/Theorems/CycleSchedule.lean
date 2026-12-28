module
public import SingleControl.Theorems.CycleFamily

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The common train_partition survives the terminal cut and changes of time -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common

section
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

open SingleControl.TransportBridge SingleControl.SignedRealization
open SingleControl.ClearanceBridge.Playback (Execution)

variable {I : Law p} {ν L : ℝ} {v : A → Cut.Passage Ω} {l : Cut.Passage Ω}
  {C : A → ℝ → ℝ} {m : Cut.OutwardLift p Y} {u : C(K,A)} {B : K → ℝ → ℝ}

/-- A common schedule including the same final cut for every parameter. -/
structure Schedule (a b L η : ℝ) (C : A → ℝ → ℝ) : Prop extends Timeline a b L η C where
  slots : ∃ r s : ℝ, a ≤ r ∧ r ≤ s ∧ s ≤ b ∧ ∃ γ δ,
    Train (η/2) r s γ ∧ Window s b L (η/2) δ ∧ ∀ i, C i = γ i + δ

theorem Schedule.resize {t : ℝ} (h : Schedule b t L η C)
    (ha : 0 ≤ b) (hab : a ≤ b) (hbt : b ≤ t) (ht : t ≤ T) :
    Schedule a T L η C := by
  obtain ⟨r,s,hr,hs,hst,γ,δ,hγ,hδ,he⟩ := h.slots
  exact ⟨h.toTimeline.resize ha hab hbt ht,r,s,hab.trans hr,hs,hst.trans ht,
    γ,δ,hγ,hδ.coast ((ha.trans hr).trans hs) hst ht,he⟩

theorem Schedule.scale (h : Schedule (ν*a) (ν*T) L η C) (hν : 0 < ν) :
    Schedule a T L η (fun i => amplitude ν (C i)) := by
  obtain ⟨r,s,hr,hs,hst,γ,δ,hγ,hδ,he⟩ := h.slots
  refine ⟨h.toTimeline.scale hν,r/ν,s/ν,(le_div_iff₀' hν).mpr hr,
    div_le_div_of_nonneg_right hs hν.le,(div_le_iff₀' hν).mpr hst,_,_,hγ.scale hν,
    Window.scale (α := δ) ?_ hν,?_⟩
  · rwa [mul_div_cancel₀ _ hν.ne']
  intro i
  rw [he,amplitude_add]

def Realize (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    {A : Type} [TopologicalSpace A] (v : A → Cut.Passage Ω) (L : ℝ) : Prop :=
  ∀ {a d T η ε : ℝ}, 0 < a → 0 < d → a+d ≤ T → 0 < η → 0 < ε →
  ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (u : C(K,A)) (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)),
    ∃ r ∈ Ico 0 d, ∃ C, Schedule a (a+r) L η C ∧
      ∃ Z : C(K,Scalar Ω), ∀ k, Acts dom c Y φ a (a+r) (F k) (C (u k))
        (recover dom (X k)) (Z k) ∧ ‖Z k - (v (u k)).operator dom.isOpen (X k)‖ < ε

theorem assemble (h : Route dom c Y φ (fun _ => l) v)
    (hk : Short dom c Y φ (l.operator dom.isOpen) L) : Realize dom c Y φ v L := by
  intro a d T η ε ha hd ht hη he K _ _ _ u X F
  obtain ⟨r,hr,α,bα,hα,U,hU⟩ := h T a (d/2) (η/2) (ε/2) ha (half_pos hd)
    (by linarith only [ht,hd]) (half_pos hη) (half_pos he) K u X F
  have har := add_pos_of_pos_of_nonneg ha hr.1
  obtain ⟨s,hs,β,hβ,Z,hZ⟩ := hk har (half_pos hd) (by linarith only [hr.2,ht] : a+r+d/2 ≤ T)
    (half_pos hη) (half_pos he) U F
  have h₁ := le_add_of_nonneg_right (a := a) hr.1
  have h₂ := le_add_of_nonneg_right (a := a+r) hs.1
  have bβ : SignalsOn (a+r) (a+r+s) (fun _ : A => β) :=
    ⟨fun _ => hβ.piece.smooth,⟨_,hβ.piece.compact,hβ.piece.support,fun _ => Subset.refl _⟩,
      fun k => (hβ.piece.smooth.continuous_iteratedDeriv k (by simp)).comp continuous_snd⟩
  refine ⟨r+s,⟨add_nonneg hr.1 hs.1,by linarith only [hr.2,hs.2]⟩,
    (fun i => α i + β),?_,Z,?_⟩
  · rw [← add_assoc]
    exact ⟨⟨bα.join bβ h₁ h₂,fun i =>
      ⟨prepend ((hα.get i).admissible ha.le) hβ ha.le h₁ h₂,
        a,a+r,le_rfl,h₁,h₂,α i,β,hα.get i,hβ,rfl⟩⟩,
      a,a+r,le_rfl,h₁,h₂,α,β,hα,hβ,fun _ => rfl⟩
  intro k
  rw [← add_assoc]
  exact ⟨(hU k).1.join (Piece.of_admissible ((hα.get (u k)).admissible ha.le)) hβ.piece h₁ h₂ (hZ k).1,
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (hZ k).2 (hU k).2).trans_eq (add_halves ε))⟩

end

section
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

open SingleControl.TransportBridge SingleControl.SignedRealization
open SingleControl.ClearanceBridge.Playback (Execution)

variable {I : Law p} {ν L : ℝ} {v : A → Cut.Passage Ω} {l : Cut.Passage Ω}
  {C : A → ℝ → ℝ} {m : Cut.OutwardLift p Y} {u : C(K,A)} {B : K → ℝ → ℝ}

variable {P : List (A → Leg dom p Y I)}

theorem train_execute [CompactSpace A] [T2Space A] (hY : ProfileLift p Y)
    (m : Cut.OutwardLift p Y) (hL : 0 < L)
    (hf : ∀ g ∈ P, Family g)
    (hs : ∀ i, clear (Cut.initial m.flow (closure Ω) L) (atIndex P i)) :
    ∃ v : A → Cut.Passage Ω, (∀ i, (v i).active = Cut.finalSet m.flow Ω L) ∧
      (∀ i, EqOn (v i).back (run (atIndex P i) ∘ m.flow.Φ (-L)) (Cut.finalSet m.flow Ω L)) ∧
      Stable dom v ∧ Realize dom c Y I.φ v L := by
  let D := Cut.initial m.flow (closure Ω) L
  have hc := Cut.compact m.flow dom.bounded hL.le
  have hi := Cut.initial_sub m.flow (Ω := closure Ω) hL.le
  obtain ⟨W,hW,hcW,hw⟩ := train_family hY (isCompact_univ.prod hc)
    (fun _ _ hx => hi hx.2) hf (fun i => by simpa using hs i)
  let l := Cut.last m.flow dom.isOpen L hL.le
  have hm : MapsTo l.back l.active D := fun _ hx => (Cut.accepted m.flow hL.le hx).1
  have hm' (i : A) (x) (hx : x ∈ l.active) :
      (i,l.back x) ∈ univ ×ˢ D := ⟨mem_univ _,hm hx⟩
  let v := hW.passage (fun _ => l) hm'
  refine ⟨v,fun _ => rfl,fun i x hx => hw i _ (hm' i x hx),?_,?_⟩
  · exact stable (v := v) (l := l) dom hc hcW (fun _ => rfl) (fun _ => rfl) hm
  exact assemble (hW.links (fun _ => l) v hm' (fun _ => rfl) (fun _ _ _ => rfl))
    (outflow I hY (realization dom hY m) hL)

end

end SingleControl.ClearanceBridge.Vary.Common
