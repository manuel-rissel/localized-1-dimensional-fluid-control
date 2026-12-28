module
public import SingleControl.LastCutSplit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rejoining the cut with the following free solution -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 55000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


open Planar.ArcControl SingleControl.Cone.Rough
open scoped InnerProductSpace
variable {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {Y : H Ω} {K : ℝ}


open SingleControl.Reset
variable {f : Drive Ω b} {P : Set (Data Ω b)} {x₀ : Solenoidal Ω}
    {l : VelocityInterpolation Ω K} {u : V Ω b} {U : ℝ → H Ω}

variable {Q : Set (Scalar Ω)} {D : Set (Drive Ω b)} {ρ θ : ℝ}
    {m : OutwardLift p Y} {dom : Domain Ω Γ}


open SingleControl.Injection

def StrongCut (dom : Domain Ω Γ) (m : OutwardLift p Y) (ν L : ℝ) (hL : 0 < L)
    (b a δ ε : ℝ) (P : Set (Data Ω b)) :=
  ∀ r ∈ P, ∀ K, ∀ l : VelocityInterpolation Ω K,
    (∃ u U, Solution l ν r.1.val (fun t => signal L a δ t • Y) r.2 0 u U) ∧
      ∀ u U, Solution l ν r.1.val (fun t => signal L a δ t • Y) r.2 0 u U →
        ∀ q, Gap ν b (⇑r.2) r.1 q → ∃ z,
          U b = curlVelocity dom z ∧
          ‖z - (last m.flow dom.isOpen L hL.le).operator dom.isOpen q‖ < ε





theorem strong_apply (hν : 0 < ν) (hL : 0 < L)
    (hb : 0 < b)
    (hstrip : StrongCut dom m ν L hL b b δ ε P)
    (r : Data Ω b) (hr : r ∈ P)
    (hu : Solution l ν r.1.val (fun t => signal L b δ t • Y) r.2 0 u U) :
    ∃ z q', U b = curlVelocity dom z ∧ Gap ν b (⇑r.2) r.1 q' ∧
      ‖z-(last m.flow dom.isOpen L hL.le).operator dom.isOpen q'‖ < ε := by
  obtain ⟨q',hq'⟩ := gap_exists dom hν hb (Lp.memLp r.2) r.1
  obtain ⟨z,hz,he'⟩ := (hstrip r hr K l).2 u U hu q' hq'
  exact ⟨z,q',hz,hq',he'⟩

end SingleControl.Cut
