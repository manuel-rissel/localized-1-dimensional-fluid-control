module
public import SingleControl.JointWallTimed

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Applying the prescription on a prescribed horizon -/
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


theorem Elementary.on_grid (h : Elementary dom c Y φ)
    (ha : 0 < a) (hd : 0 < d) (ht : a+n*d = T) (hη : 0 < η) (he : 0 < ε)
    (J : ℕ → Update Ω)
    (hj : ∀ k < n, if k = 0 then J k = recover dom else J k ∈ motions dom (Hamilton.motions Ω))
    [CompactSpace K] [T2Space K] (p : C(K,Data Ω T)) :
    ∃ α, Admissible T a η α ∧ ∃ Z : C(K,Scalar Ω), ∀ k,
      Acts dom c Y φ 0 T (p k).2 α (p k).1 (Z k) ∧ Timed 1 a d ε J (p k) n (Z k) := by
  have h' := h.timed ha hd ht.le hη he J hj p
  rw [ht] at h'
  exact h'

end SingleControl.JointWall
