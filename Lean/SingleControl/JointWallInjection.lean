module
public import SingleControl.JointWallEndpoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The one-trace availability needed during injection -/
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


/-- A single smooth trace, zero normal input and compact families of
its time coefficient. The clock for that coefficient starts at zero.
The joint scalar controls produced here use absolute time. -/
def Injectable (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (ψ : Plane → ℝ) : Prop :=
  ∀ (T a d η ε : ℝ), 0 < a → 0 < d → a+d ≤ T → 0 < η → 0 < ε →
    ∀ (K L : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
      [TopologicalSpace L] [CompactSpace L] [T2Space L],
      ∀ (X : C(K,Scalar Ω)) (f : C(K,Drive Ω T)) (A : L → ℝ → ℝ),
      (∀ y, ContDiff ℝ ∞ (A y)) →
      (∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo 0 d ∧ ∀ y, tsupport (A y) ⊆ J) →
      (∀ n : ℕ, Continuous (fun i : L × ℝ => iteratedDeriv n (A i.1) i.2)) →
      ∃ B, Family L (a+d) a η B ∧ ∃ Z : C(K × L,Scalar Ω), ∀ k y,
        Acts dom c Y φ a (a+d) (f k) (B y) (recover dom (X k)) (Z (k,y)) ∧
        ∀ z G, Vorticity dom d (X k) (fun t => f k (a+t))
          (fun t x => A y t * ψ x) z G → ‖Z (k,y)-z d‖ < ε

end SingleControl.JointWall
