module
public import SingleControl.SignedForward

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact physical kick after a list with one-sided clearance -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


open SingleControl.Separate
variable {I : Set ℝ} {b : List (Probe I × ℝ)} {m : Cut.OutwardLift p Y} {L : ℝ}

def path_clear (dom : Domain Ω Γ) (p : Densities c) (C : Set Plane) :
    List (Probe I × ℝ) → Prop
  | [] => True
  | (k,t) :: b => (∀ x ∈ C, ∀ r ∈ Icc 0 t, (motion dom p k).Φ r x ∉ inlet c) ∧
      path_clear dom p ((motion dom p k).Φ t '' C) b

theorem walk_forward (hY : ProfileLift p Y) (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (he : eligible dom p Y b) (hs : path_clear dom p C b) :
    Move dom p Y C (walk dom p b) ∧ MapsTo (walk dom p b) C (closure Ω) := by
  induction b generalizing C with
  | nil => exact ⟨identity dom p Y C,fun _ hx => hi hx⟩
  | cons z b ih =>
    obtain ⟨k,t⟩ := z
    have h := he (k,t) List.mem_cons_self
    obtain ⟨hm,hp⟩ := permitted_forward (k := k) hY h.2 hc hi h.1 hs.1
    have h' : eligible dom p Y b := fun z hz => he z (List.mem_cons_of_mem _ hz)
    obtain ⟨hf,hg⟩ := ih (hc.image hm.cont) (image_subset_iff.mpr hp) h' hs.2
    exact ⟨hm.comp hf,fun _ hx => hg (mem_image_of_mem _ hx)⟩

/-- Exact active set and backward map of the physical impulse. The list
starts at the points surviving the cut, and is read in backward order. -/
theorem walk_kick (hY : ProfileLift p Y) (hcut : Cut.realizes m dom) (hL : 0 < L)
    (he : eligible dom p Y b) (hs : path_clear dom p (Cut.initial m.flow (closure Ω) L) b) :
    ∃ v : Cut.Passage Ω, v.active = Cut.finalSet m.flow Ω L ∧
      v.back = walk dom p b ∘ m.flow.Φ (-L) ∧
      Mesh.Kick dom c Y p.u (v.operator dom.isOpen) (-L) L := by
  have h := (walk_forward hY (Cut.compact m.flow dom.bounded hL.le)
    (Cut.initial_sub m.flow (Ω := closure Ω) hL.le) he hs).1
  let l := Cut.last m.flow dom.isOpen L hL.le
  have hm : MapsTo l.back l.active (Cut.initial m.flow (closure Ω) L) :=
    fun _ hx => (Cut.accepted m.flow hL.le hx).1
  refine ⟨h.passage l hm,rfl,rfl,?_⟩
  intro a d T η ε
  exact h.kick hY hcut hL

/-- The probe list can also precede an already verified backward move.
This models the lift succeeding the probes in physical time. -/
theorem walk_after {w : Plane → Plane} (hY : ProfileLift p Y)
    (h : Move dom p Y C w) (hc : IsCompact C) (hi : MapsTo w C (closure Ω))
    (he : eligible dom p Y b) (hs : path_clear dom p (w '' C) b) :
    Move dom p Y C (walk dom p b ∘ w) :=
  h.comp (walk_forward hY (hc.image h.cont) (image_subset_iff.mpr hi) he hs).1

end SingleControl.Signed
