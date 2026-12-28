module
public import SingleControl.CopiesLeg
import Mathlib.Tactic.Linarith

/-! # Reproducing many balanced pairs without accumulating primitive costs -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

def Reached (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (a b η : ℝ) {K : Type} [TopologicalSpace K] (F : C(K,Drive Ω T)) (X : C(K,Scalar Ω)) :
    Set C(K,Scalar Ω) :=
  {Z | ∃ α, Admissible b a η α ∧
    ∀ k, Acts dom c Y φ a b (F k) α (recover dom (X k)) (Z k)}

variable {r s : ℝ} {U : C(K,Scalar Ω)}
theorem play_pair (hg : CopiesLeg dom c Y φ G w e) (hj : CopiesLeg dom c Y φ J (-w) e)
    (he : e+e < η) (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 < r) (hs : 0 < s)
    (ht : b+r+s ≤ T) (hx : U ∈ closure (Reached dom c Y φ a b η F X)) :
    ∃ V W : C(K,Scalar Ω), (∀ k, G b r (F k) (U k) (V k)) ∧
      (∀ k, J (b+r) s (F k) (V k) (W k)) ∧
      W ∈ closure (Reached dom c Y φ a (b+r+s) η F X) := by
  let A := Reached dom c Y φ a b η F X
  let B := {V | ∃ Q ∈ A, Takes dom c Y φ b (b+r) w e F Q V}
  have hb := ha.trans hab
  have hb' : b ≤ b+r := le_add_of_nonneg_right hr.le
  have hb'' : b+r ≤ b+r+s := le_add_of_nonneg_right hs.le
  obtain ⟨V,hV,hV'⟩ := hg.advance (B := B) hb hr (hb''.trans ht) hx
    (fun x h z h' => ⟨x,h,h'⟩)
  have step : ∀ x ∈ B, ∀ z, Takes dom c Y φ (b+r) (b+r+s) (-w) e F x z →
      z ∈ Reached dom c Y φ a (b+r+s) η F X := by
    rintro x ⟨q,⟨γ,hγ,hq⟩,α,hα,hx'⟩ z ⟨β,hβ,hz⟩
    have h := (hα.add hβ hb hb' hb'').balanced (add_neg_cancel w) he
    refine ⟨γ+(α+β),JointWall.append ha hab (hb'.trans hb'') hγ h,?_⟩
    exact fun k => (hq k).append hγ h hab (hb'.trans hb'')
      ((hx' k).join hα hβ hb' hb'' (hz k))
  obtain ⟨W,hW,hW'⟩ := hj.advance (hb.trans hb') hs ht hV' step
  exact ⟨V,W,hV,hW,hW'⟩

end SingleControl.Reversal
