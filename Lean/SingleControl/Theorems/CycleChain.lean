module
public import SingleControl.Theorems.CycleTrain

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Retaining the common partition through compact approximation -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

open SingleControl.ClearanceBridge.Playback (Cycles)

variable {G J : A → RunLeg Ω} {W : A → ℝ} {u : C(K,A)}

def Chain (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (a b η : ℝ) {K : Type} [TopologicalSpace K] (u : C(K,A)) (F : C(K,Drive Ω T)) (X : C(K,Scalar Ω)) :
    Set C(K,Scalar Ω) :=
  {Z | ∃ α, SignalsOn a b α ∧ Train η a b α ∧
    ∀ k, Acts dom c Y φ a b (F k) (α (u k)) (recover dom (X k)) (Z k)}

variable {r s : ℝ} {U : C(K,Scalar Ω)}
theorem train_step (hc : Continuous W) (hw : ∀ i, 0 < W i) (hg : CopiesAt dom c Y φ G W e) (hj : CopiesAt dom c Y φ J (-W) e)
    (he : e+e < η) (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 < r) (hs : 0 < s)
    (ht : b+r+s ≤ T) (hx : U ∈ closure (Chain dom c Y φ a b η u F X)) :
    ∃ V W : C(K,Scalar Ω), (∀ k, G (u k) b r (F k) (U k) (V k)) ∧
      (∀ k, J (u k) (b+r) s (F k) (V k) (W k)) ∧
      W ∈ closure (Chain dom c Y φ a (b+r+s) η u F X) := by
  let A := Chain dom c Y φ a b η u F X
  let B := {V | ∃ Q ∈ A, TakesAt dom c Y φ b (b+r) W e u F Q V}
  have hb := ha.trans hab
  have hb' : b ≤ b+r := le_add_of_nonneg_right hr.le
  have hb'' : b+r ≤ b+r+s := le_add_of_nonneg_right hs.le
  obtain ⟨V,hV,hV'⟩ := hg.advance (B := B) hb hr (hb''.trans ht) hx
    (fun x h z h' => ⟨x,h,h'⟩)
  have step : ∀ x ∈ B, ∀ z, TakesAt dom c Y φ (b+r) (b+r+s) (-W) e u F x z →
      z ∈ Chain dom c Y φ a (b+r+s) η u F X := by
    rintro x ⟨q,⟨γ,bγ,hγ,hq⟩,α,bα,hα,hx'⟩ z ⟨β,bβ,hβ,hz⟩
    have h : Train η b (b+r+s) (α + β) :=
      .pair hb (lt_add_of_pos_right _ hr) (lt_add_of_pos_right _ hs) hc hw he hα hβ
    refine ⟨γ+(α+β),bγ.join (bα.join bβ hb' hb'') hab (hb'.trans hb''),
      hγ.append h,?_⟩
    exact fun k => (hq k).append ((hγ.get (u k)).admissible ha) ((h.get (u k)).admissible hb)
      hab (hb'.trans hb'') ((hx' k).join (hα _) (hβ _) hb' hb'' (hz k))
  obtain ⟨W,hW,hW'⟩ := hj.advance (hb.trans hb') hs ht hV' step
  exact ⟨V,W,hV,hW,hW'⟩
variable {U : C(K,Scalar Ω)} {ds : List (ℝ × ℝ)}

theorem train_list (hc : Continuous W) (hw : ∀ i, 0 < W i) (hg : CopiesAt dom c Y φ G W e) (hj : CopiesAt dom c Y φ J (-W) e)
    (he : e+e < η) (ha : 0 ≤ a) (hab : a ≤ b)
    (hv : Valid ds) (ht : Ends b ds ≤ T)
    (hx : U ∈ closure (Chain dom c Y φ a b η u F X)) :
    ∃ Z : C(K,Scalar Ω), (∀ k, Played (G (u k)) (J (u k)) (F k) b (U k) ds (Z k)) ∧
      Z ∈ closure (Chain dom c Y φ a (Ends b ds) η u F X) := by
  induction ds generalizing b U with
  | nil => exact ⟨U,fun _ => rfl,hx⟩
  | cons p ds ih =>
    obtain ⟨r,s⟩ := p
    obtain ⟨hr,hs⟩ := hv (r,s) List.mem_cons_self
    have hv' : Valid ds := fun p hp => hv p (List.mem_cons_of_mem _ hp)
    obtain ⟨V,W,hV,hW,hW'⟩ := train_step hc hw hg hj he ha hab hr hs
      ((hv'.bounds _).trans ht) hx
    obtain ⟨Z,hZ,hZ'⟩ := ih (hab.trans ((le_add_of_nonneg_right hr.le).trans
      (le_add_of_nonneg_right hs.le))) hv' ht hW'
    exact ⟨Z,fun k => ⟨_,_,hV k,hW k,hZ k⟩,hZ'⟩

theorem trains (hc : Continuous W) (hw : ∀ i, 0 < W i) (hg : CopiesAt dom c Y φ G W e) (hj : CopiesAt dom c Y φ J (-W) e)
    (he : e+e < η) (hη : 0 < η) (ha : 0 ≤ a) (hv : Valid ds) (ht : Ends a ds ≤ T)
    (u : C(K,A)) (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) (hε : 0 < ε) :
    ∃ α, SignalsOn a (Ends a ds) α ∧ Train η a (Ends a ds) α ∧ ∃ W : C(K,Scalar Ω), ∀ k,
      Acts dom c Y φ a (Ends a ds) (F k) (α (u k)) (recover dom (X k)) (W k) ∧
      ∃ z, Played (G (u k)) (J (u k)) (F k) a (X k) ds z ∧ ‖W k - z‖ < ε := by
  have hx : X ∈ Chain dom c Y φ a a η u F X :=
    ⟨0,.idle A a a,.idle hη a,fun _ _ _ hx => hx⟩
  obtain ⟨Z,hZ,hZ'⟩ := train_list hc hw hg hj he ha le_rfl hv ht (subset_closure hx)
  obtain ⟨W,⟨α,bα,hα,hW⟩,hW'⟩ := Metric.mem_closure_iff.mp hZ' ε hε
  refine ⟨α,bα,hα,W,fun k => ⟨hW k,Z k,hZ k,?_⟩⟩
  rw [← dist_eq_norm,dist_comm]
  exact (ContinuousMap.dist_apply_le_dist k).trans_lt hW'


end SingleControl.ClearanceBridge.Vary.Common
