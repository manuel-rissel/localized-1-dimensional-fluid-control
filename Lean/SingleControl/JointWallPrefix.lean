module
public import SingleControl.JointWallEnd

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The input class for the restricted force -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 50000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


theorem initial_acts_full (u : Preparation dom a b ε P) (p : Data Ω T)
    (r : Data Ω b) (hr : r = (p.1,initialDrive u.stop p.2))
    (h : Acts dom c Y φ 0 b r.2 α r.1 q ∧
      Timed 1 a ((b-a)/u.count) u.tolerance u.J r u.count q) :
    Acts dom c Y φ 0 b p.2 α p.1 q ∧ u.ends p q := by
  have he : p.1 = r.1 := (congrArg Prod.fst hr).symm
  have hf : r.2 = initialDrive u.stop p.2 := congrArg Prod.snd hr
  refine ⟨?_,ending_on_grid u p r hr h.2⟩
  exact he.symm ▸ (actions_drive u.stop p.2 r.2 hf h.1)

end SingleControl.JointWall
