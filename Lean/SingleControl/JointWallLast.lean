module
public import SingleControl.JointWallStage

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A common rearrangement after the target-dependent wall pulses -/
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


open Planar.Approximation
variable {W : Set (TestSpace Ω)}


theorem Elementary.last (h : Elementary dom c Y φ) (hc : IsCompact P) (hw : IsCompact W)
    (hη : 0 < η) (u : TestPlan dom ψ P W b η ε) (X : C(P × W,Scalar Ω)) :
    ∃ β, Admissible T u.run.b η β ∧ ∃ Z : C(P × W,Scalar Ω),
      ∃ s ∈ Ico 0 u.run.ζ, ∀ i : P × W,
        Acts dom c Y φ u.run.b T i.1.val.2 β (recover dom (X i)) (Z i) ∧
        ∃ v : Solenoidal Ω, ‖v-u.run.update (X i)‖ < u.run.ζ/2 ∧
          u.run.last i.1.val s v (Z i) := by
  let : CompactSpace P := isCompact_iff_compactSpace.mp hc
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  have ha := u.run.aux.pre.start.trans u.run.time.1
  have hd := sub_pos.mpr u.run.time.2
  have ht := (add_sub_cancel u.run.b T).le
  have hm : Quick dom c Y φ (Grid.pull u.run.aux.area) :=
    h.allowed (show Hamilton.Allowed Ω u.run.aux.g from u.run.aux.backward)
  obtain ⟨β,hβ,Z,s,hs,hZ⟩ := hm.slot ha hd ht hη (half_pos u.run.margin.1) X (drivePair P W)
  rw [add_sub_cancel] at hβ hZ
  exact ⟨β,hβ,Z,s,⟨hs.1,hs.2.trans (half_lt_self u.run.margin.1)⟩,hZ⟩

end SingleControl.JointWall
