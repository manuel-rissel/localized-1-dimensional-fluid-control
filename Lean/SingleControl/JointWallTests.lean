module
public import SingleControl.JointWallAssemble

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical test-space steering from the two local realization properties -/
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


theorem implemented (hm : Elementary dom c Y φ) (hi : Injectable dom c Y φ ψ)
    (hY : ProfileLift m Y) (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hc : IsCompact P) (hw : IsCompact W) (hη : 0 < η) (u : TestPlan dom ψ P W b η ε) :
    u.Implemented m φ := by
  obtain ⟨α,B,β,_,_,_,hA,Z,hZ⟩ := assemble hm hi hc hw hη u
  refine ⟨_,earlier hA u.start.1.le,?_⟩
  intro p hp F hF
  let i : P := ⟨p,hp⟩
  refine ⟨⟨fun y => reconstruction dom.curl_bijective (Z (i,y)),
    (reconstruction dom.curl_bijective).continuous.comp
      (Z.continuous.comp (continuous_const.prodMk continuous_id))⟩,?_⟩
  intro y
  have hu := (hZ i y).1.force (T := T) le_rfl le_rfl hF
  exact ⟨hu.endpoint hY hφ hne u.run.aux.pre.start u.start.2 (hA.valid y) hF,(hZ i y).2⟩

theorem steer_tests (hm : Elementary dom c Y φ) (hi : Injectable dom c Y φ ψ)
    (hY : ProfileLift m Y) (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x)
    (hp : ∃ x ∈ frontier Ω, ψ x ≠ 0)
    {data : Set (H Ω × (ℝ → H Ω))} (hb : 0 ≤ b) (hbt : b < T)
    (hc : IsCompact P) (hD : Covers P data) (hη : 0 < η) :
    SteerTests dom m φ 1 T b η data :=
  steer_tests_of_realization dom hψ hn hp hb hbt hc hD hη
    (fun _ hw _ _ u => implemented hm hi hY hφ hne hc hw.1 hη u)

end SingleControl.JointWall
