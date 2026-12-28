module
public import SingleControl.JointWallGrid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # An action on initial data with a restricted force -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 63000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


theorem actions_drive (h : b ≤ T) (f : Drive Ω T) (g : Drive Ω b)
    (hg : g = initialDrive h f) (hr : Acts dom c Y φ 0 b g α x q) :
    Acts dom c Y φ 0 b f α x q := by
  refine hr.force (T := b) le_rfl le_rfl ?_
  rw [hg]
  exact initialDrive_ae h f

end SingleControl.JointWall
