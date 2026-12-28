module
public import SingleControl.SignedWord
public import SingleControl.WeightedRealization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction of physical boundary control to local inlet availability -/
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


theorem nonzero (p : Densities c) : ∃ y, p.u y ≠ 0 := by
  obtain ⟨y,hy,hy'⟩ := exists_between c.pos
  exact ⟨y,(p.in_pos y ⟨hy,hy'⟩).ne'⟩

/-- Local availability supplies all signed harmonic motions needed
for the reset and for the final rearrangement. -/
theorem elementary (hY : ProfileLift p Y) (hl : LocalTraces dom c Y p.u) :
    Elementary dom c Y p.u := by
  have hφ := Inlet.inlet_trace p
  have hn := nonzero p
  have hw := weighted_control dom hY hφ hn
  obtain ⟨E,ho,hne,hp⟩ := patch hl
  obtain ⟨m,hcut,hs⟩ := Cut.clearing_cut dom hY
  exact (words hw hl hp m).clear ho hne hs hcut hY hφ hn

theorem test_control (hY : ProfileLift p Y) (hl : LocalTraces dom c Y p.u) :
    Wall.TestControl dom p p.u :=
  hl.testControl (elementary hY hl) hY (Inlet.inlet_trace p) (nonzero p)

theorem controls (hY : ProfileLift p Y) (hl : LocalTraces dom c Y p.u) :
    Wall.Controls p p.u :=
  (test_control hY hl).controls

/-- Conditional form of the single boundary profile theorem. The
remaining geometric and analytic requirement is localized saturation. -/
theorem boundary_of_local_traces
    (h : ∀ Ω Γ : Set Plane, ∀ dom : Domain Ω Γ, ∀ c : Arcs Ω Γ, ∀ p : Densities c,
      ∀ Y : H Ω, ProfileLift p Y → LocalTraces dom c Y p.u) :
    Wall.BoundaryStatement := by
  apply boundary_of_local
  intro Ω Γ dom c p Y hY
  have hl := h Ω Γ dom c p Y hY
  exact ⟨hl,elementary hY hl⟩

end SingleControl.Signed
