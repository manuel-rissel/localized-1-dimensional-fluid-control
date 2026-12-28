module
public import SingleControl.JointWallDrift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The compact pulse realization property for the physical inlet cone -/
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


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


variable {J : Set ℝ} {L : Type} [TopologicalSpace L] {B : L → ℝ → ℝ}


/-- Fixed-time conversion for the one-sided cone of arclength corrections.
Normal integrals agree exactly and all amplitude derivatives depend
continuously on the control parameter independently of the data. -/
def ConeRealization (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (φ : ℝ → ℝ) : Prop :=
  ∀ {T η ε : ℝ}, 0 < T → 0 < η → 0 < ε →
  ∀ {K L : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L],
    ∀ (X : C(K,Solenoidal Ω)) (f : C(K,Drive Ω T))
      {I J : Set ℝ} {A : L → ℝ → ℝ},
    Cone.Background T T I A → ∀ G D : C(L,Signals c T),
    (∀ k, JointTrace c φ (A k) (G k)) →
    (∀ k, ∀ᵐ t ∂time T, D k t ∈ (Cone.Inlet.directions p φ).carrier) →
    IsCompact J → J ⊆ Ioo 0 T → (∀ k, ∀ᵐ t ∂time T, t ∉ J → D k t = 0) →
    ∃ B, Realizes dom Y φ X f A (G + D) B η ε

end SingleControl.JointWall
