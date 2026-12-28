module

public import SingleControl.CollarClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Displacement and jump concatenation for surviving physical paths
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

variable {x₀ x y : Plane} {P : Projection w z f R} {A : List (Action w f Ω)}
  {a : Leg U → Action w f Ω} {W : List (Leg U)} {D : Set Plane}
  {r K C M ε : ℝ}

namespace Walk

theorem short (hw : Walk r D A x y) (hr : |r| ≤ 1) (hK : 0 ≤ K) (hh : 0 < h)
    (he : ∀ a ∈ A, ∀ x ∈ D, ‖a.flow.Z x‖ ≤ K*h) :
    Walk r {p | p ∈ D ∧ dist p x ≤ A.length * (K*h)} A x y := by
  induction hw with
  | nil hx => exact .nil ⟨hx,by simp⟩
  | leg a x hc =>
    refine .leg a x (fun t ht => ⟨hc t ht,?_⟩)
    simpa using a.travel (x := x) hr ht hh hK (fun v hv =>
      he a List.mem_cons_self _ (hc v ⟨hv.1,hv.2.le.trans ht.2⟩))
  | @append A B x y z p q ih ig =>
    have h₁ := ih (fun k hk => he k (List.mem_append_left _ hk))
    have h₂ := ig (fun k hk => he k (List.mem_append_right _ hk))
    rw [List.length_append,Nat.cast_add,add_mul]
    apply Walk.append (y := y)
    · apply h₁.mono
      intro p hp
      exact ⟨hp.1,hp.2.trans (le_add_of_nonneg_right (by positivity))⟩
    apply h₂.mono
    intro z hz
    exact ⟨hz.1,(dist_triangle _ y _).trans ((add_le_add hz.2 h₁.ends.2.2).trans_eq (add_comm _ _))⟩

theorem jumps (hw : Walk 1 D A x y) (hA : W.map a = A)
    (he : ∀ l ∈ W, ∀ p ∈ D, (∀ t ∈ Icc (0:ℝ) 1, (a l).path 1 p t ∈ D) →
      PacketCut.Jumps (P.B x₀) ε [l] (P.scaled h p) (P.scaled h ((a l).path 1 p 1))) :
    PacketCut.Jumps (P.B x₀) ε W (P.scaled h x) (P.scaled h y) := by
  induction hw generalizing W with
  | nil hx =>
    rw [List.map_eq_nil_iff.mp hA]
    exact .nil _
  | leg A x hc =>
    obtain ⟨l,rfl,rfl⟩ := List.map_eq_singleton_iff.mp hA
    exact he _ List.mem_cons_self _ (by simpa [Action.start] using hc _ (left_mem_Icc.mpr zero_le_one)) hc
  | append _ _ ih ig =>
    obtain ⟨W₁,W₂,rfl,h₁,h₂⟩ := List.map_eq_append_iff.mp hA
    exact (ih h₁ (fun l hl => he l (List.mem_append_left _ hl))).append
      (ig h₂ (fun l hl => he l (List.mem_append_right _ hl)))

end Walk
end SingleControl.CollarWave
