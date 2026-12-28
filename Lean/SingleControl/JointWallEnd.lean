module
public import SingleControl.JointWallDrive

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The prescribed terminal time on the restricted data -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 60000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


theorem ending_on_grid (u : Preparation dom a b ε P) (p : Data Ω T)
    (r : Data Ω b) (hr : r = initialData u.stop p)
    (h : Timed 1 a ((b-a)/u.count) u.tolerance u.J r u.count q) :
    u.ends p q := by
  exact (congrArg (fun w => Timed 1 a ((b-a)/u.count) u.tolerance u.J w u.count q) hr).mp h

end SingleControl.JointWall
