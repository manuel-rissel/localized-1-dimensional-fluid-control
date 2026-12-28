module
public import SingleControl.LastCutApply

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The intermediate vorticity before the last delay -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 245000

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

theorem middle_cut (hY : ProfileLift p Y) (hν : 0 < ν) (hL : 0 < L)
    {a : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : StrongCut dom m ν L hL a a δ ε (initialData hab '' P))
    (r : Data Ω b) (hr : r ∈ P)
    (hu : Solution l ν r.1.val (fun t => signal L a δ t • Y) r.2 0 u U) :
    ∃ z q', U a = curlVelocity dom z ∧ Gap ν a (⇑r.2) r.1 q' ∧
      ‖z-(last m.flow dom.isOpen L hL.le).operator dom.isOpen q'‖ < ε := by
  obtain ⟨v,hv⟩ := cut_prefix dom hY hab (x₀ := r.1) hu
  obtain ⟨z,q',hz,hq',he⟩ := strong_apply hν hL ha hs
    (r.1,initialDrive hab r.2) (mem_image_of_mem (initialData hab) hr) hv
  exact ⟨z,q',hz,gap_prefix r hab _ hq',he⟩

end SingleControl.Cut
