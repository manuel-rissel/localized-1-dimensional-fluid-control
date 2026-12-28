module
public import SingleControl.SignedBracket

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Concatenating exact and limiting probes before a cut -/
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


variable {q : Extension.Flow (closure Ω) ψ} {T L : ℝ} {m : Cut.OutwardLift p Y}
    {w b : Plane → Plane}

/-- A backward move on a compact test set. The suffix passage can be
arbitrary. This permits the ideal probe flows to be composed directly,
without tracking nearby partial trajectories at each composition. -/
structure Move (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω)
    (C : Set Plane) (w : Plane → Plane) : Prop where
  cont : Continuous w
  area : MeasurePreserving w volume volume
  stays : MapsTo w (C ∩ Ω) Ω
  links : ∀ l v : Cut.Passage Ω, MapsTo l.back l.active C → v.active = l.active →
    EqOn v.back (w ∘ l.back) l.active → Links dom c Y p.u l v

def Move.passage (h : Move dom p Y C w) (l : Cut.Passage Ω)
    (hm : MapsTo l.back l.active C) : Cut.Passage Ω where
  active := l.active
  back := w ∘ l.back
  meas := l.meas
  area := h.area.comp l.area
  stays := fun _ hx => h.stays ⟨hm hx,l.stays hx⟩

theorem Move.comp (h : Move dom p Y C w) (h' : Move dom p Y (w '' C) b) :
    Move dom p Y C (b ∘ w) := by
  refine ⟨h'.cont.comp h.cont,h'.area.comp h.area,?_,?_⟩
  · intro x hx
    exact h'.stays ⟨mem_image_of_mem _ hx.1,h.stays hx⟩
  intro l v hm ha hb
  let u := h.passage l hm
  exact (h.links l u hm rfl (fun _ _ => rfl)).comp
    (h'.links u v (fun _ hx => mem_image_of_mem _ (hm hx)) ha hb)

theorem Move.kick (h : Move dom p Y (Cut.initial m.flow (closure Ω) L) w)
    (hY : ProfileLift p Y) (hcut : Cut.realizes m dom) (hL : 0 < L) :
    Mesh.Kick dom c Y p.u ((h.passage (Cut.last m.flow dom.isOpen L hL.le)
      (fun _ hx => (Cut.accepted m.flow hL.le hx).1)).operator dom.isOpen) (-L) L := by
  intro a d T η ε
  let l := Cut.last m.flow dom.isOpen L hL.le
  have hm : MapsTo l.back l.active (Cut.initial m.flow (closure Ω) L) :=
    fun _ hx => (Cut.accepted m.flow hL.le hx).1
  exact (h.links l (h.passage l hm) hm rfl (fun _ _ => rfl)).kick (last_kick hY hcut hL)

theorem probe_move (hY : ProfileLift p Y) (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (h : Moves (probes dom p Y) (inlet c)ᶜ C w) :
    Move dom p Y C w := by
  have h' := move_sub h probes_sub
  refine ⟨continuous_moves h,SingleControl.Chart.word_area h',
    SingleControl.Chart.word_inside dom (inlet_closed c).isOpen_compl (disjoint c) h',?_⟩
  intro l v hm ha hb
  exact probe_limit hY hc hi hm ha hb (fun _ he =>
    ⟨w,h,fun _ _ => by simpa using he⟩)

theorem Generated.move (ha : Generated dom p Y q.Z) (hY : ProfileLift p Y)
    (hc : IsCompact C) (hi : C ⊆ closure Ω) (ht : 0 ≤ T)
    (hs : ∀ x ∈ C, ∀ t ∈ Icc 0 T, q.Φ t x ∉ inlet c) :
    Move dom p Y C (q.Φ T) := by
  refine ⟨q.joint.continuous.comp (continuous_const.prodMk continuous_id),
    (Switched.generator q le_rfl).area T,
    fun x hx => ha.inside (q := q) hx.2 ht (hs x hx.1),?_⟩
  intro l v hm hv hb
  exact probe_limit hY hc hi hm hv hb (fun _ => ha.words (q := q) hc hi ht hs)

end SingleControl.Signed
