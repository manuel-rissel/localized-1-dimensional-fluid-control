module
public import SingleControl.MeshAppend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Fitting a fixed impulse after a compactly supported program -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse (primitive)

theorem Supported.shorten (h : Supported a b B) (ha : 0 ≤ a) (hab : a < b) :
    ∃ s ∈ Ioo a b, Supported a s B := by
  obtain ⟨J,hB,hJ⟩ := h
  obtain ⟨s,⟨hs,hs'⟩,hu⟩ : ∃ s ∈ Ioo a b, J ⊆ Ioo a s := by
    rcases J.eq_empty_or_nonempty with hj|hj
    · obtain ⟨s,ha,hb⟩ := exists_between hab
      exact ⟨s,⟨ha,hb⟩,by simp [hj]⟩
    obtain ⟨r,hr,hm⟩ := hB.compact.exists_isMaxOn hj continuous_id.continuousOn
    obtain ⟨s,hs,hs'⟩ := exists_between (hJ hr).2
    exact ⟨s,⟨(hJ hr).1.trans hs,hs'⟩,fun t ht => ⟨(hJ ht).1,(hm ht).trans_lt hs⟩⟩
  exact ⟨s,⟨hs,hs'⟩,J,background (fun y => (hB.valid y).smooth) hB.compact
    (hu.trans (Ioo_subset_Ioo_left ha)) hB.common hB.joint,hu⟩

theorem uniform_piece (h : Piece s b w e β) (hs : 0 ≤ s) :
    Supported s b (fun _ : L => β) := by
  refine ⟨tsupport β,background (fun _ => h.smooth) h.compact
    (h.support.trans (Ioo_subset_Ioo_left hs)) (fun _ => Subset.rfl) ?_,h.support⟩
  exact fun n => (h.smooth.continuous_iteratedDeriv n (by simp)).comp continuous_snd

theorem Budget.augment (h : Budget a b A B 0 η) (hB : Supported a s B)
    (hβ : Piece s b w e β) (ha : 0 ≤ a) (has : a ≤ s) (hsb : s ≤ b) :
    Budget a b A (B + fun _ => β) w (η+e) := by
  have hu := uniform_piece (L := L) hβ (ha.trans has)
  refine ⟨hB.join hu ha has hsb,?_,?_⟩
  · intro y
    rw [Pi.add_apply,primitive_sum (hB.smooth y).continuous hβ.smooth.continuous,
      h.total,hβ.total,add_zero]
  intro y t ht
  rw [Pi.add_apply,primitive_sum (hB.smooth y).continuous hβ.smooth.continuous,
    add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add (h.bound y t ht) (hβ.bound t ⟨ha.trans ht.1,ht.2⟩))

end SingleControl.Mesh
