module
public import SingleControl.JointWallSlot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Induction over the physical reset schedule -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


theorem whole (ha : 0 ≤ a) (h : Admissible b a η α) : Admissible b 0 η α :=
  { h with support := h.support.trans (Ioo_subset_Ioo_left ha) }

theorem Elementary.choose (h : Elementary dom c Y φ) {J : Update Ω}
    (hj : if n = 0 then J = recover dom else J ∈ motions dom (Hamilton.motions Ω)) :
    ∃ R, Quick dom c Y φ R ∧ ∀ x, J x = recover dom (R x) := by
  split at hj
  · exact ⟨id,quick_id _ _ _ _,fun _ => by rw [hj]; rfl⟩
  exact h.motion hj

theorem Elementary.timed (h : Elementary dom c Y φ)
    (ha : 0 < a) (hd : 0 < d) (ht : a+n*d ≤ T) (hη : 0 < η) (he : 0 < ε)
    (J : ℕ → Update Ω)
    (hj : ∀ k < n, if k = 0 then J k = recover dom else J k ∈ motions dom (Hamilton.motions Ω))
    [CompactSpace K] [T2Space K] (p : C(K,Data Ω T)) :
    ∃ α, Admissible (a+n*d) a η α ∧ ∃ Z : C(K,Scalar Ω), ∀ k,
      Acts dom c Y φ 0 (a+n*d) (p k).2 α (p k).1 (Z k) ∧ Timed 1 a d ε J (p k) n (Z k) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at ht ⊢
    obtain ⟨S,hS⟩ := initial_continuous dom zero_lt_one ha ht
    exact ⟨0,(silent Unit hη _ _).valid (),S.comp p,
      fun k => ⟨initial_acts dom c Y φ ha (hS (p k)),hS (p k)⟩⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at ht ⊢
    obtain ⟨α,hα,X,hX⟩ := ih ((le_add_of_nonneg_right hd.le).trans ht)
      (fun i hi => hj i (Nat.lt_succ_of_lt hi))
    obtain ⟨R,hR,hJ⟩ := h.choose (hj n (Nat.lt_succ_self _))
    have hb : a ≤ a+n*d := le_add_of_nonneg_right (by positivity)
    have hb' := ha.trans_le hb
    obtain ⟨β,hβ,Z,s,hs,hZ⟩ := hR.slot hb' hd ht hη he X
      ⟨fun k => (p k).2,p.continuous.snd⟩
    have hb'' : a+n*d ≤ a+n*d+d := le_add_of_nonneg_right hd.le
    refine ⟨α+β,append ha.le hb hb'' hα hβ,Z,?_⟩
    intro k
    obtain ⟨hh,v,hv,hg⟩ := hZ k
    refine ⟨(hX k).1.append (whole ha.le hα) hβ hb'.le hb'' hh,
      X k,(hX k).2,v,by rwa [hJ],s,hs,?_⟩
    simp only [add_assoc] at hg
    exact hg

end SingleControl.JointWall
