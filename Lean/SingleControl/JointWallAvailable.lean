module
public import SingleControl.JointWallCoupled

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Approximation of effective endpoint families by a single common amplitude -/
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


/-- A physical family approximates a given normal amplitude and trace.
The parameter y selects the controls. The independent parameter k
selects the initial state and the body force. -/
def Realizes (dom : Domain Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (X : C(K,Solenoidal Ω)) (f : C(K,Drive Ω d)) (A : L → ℝ → ℝ)
    (G : C(L,Signals c d)) (B : L → ℝ → ℝ) (η ε : ℝ) : Prop :=
  (∃ J : Set ℝ, Cone.Background d d J B) ∧
  (∀ y, Pulse.primitive (B y) d = Pulse.primitive (A y) d) ∧
  (∀ y t, |Pulse.primitive (B y) t - Pulse.primitive (A y) t| < η) ∧
  ∀ k y g, JointTrace c φ (B y) g → ∀ z q,
    Reads dom Y (X k) (f k) (B y) g z →
    Reads dom Y (X k) (f k) (A y) (G y) q → ‖z-q‖ < ε

/-- Availability restricted to a single extra trace at viscosity one.
All amplitudes are smooth with a common compact support. -/
def Available (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ p : ℝ → ℝ) : Prop :=
  ∀ d η ε : ℝ, 0 < d → 0 < η → 0 < ε →
  ∀ (K L : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L],
  ∀ (X : C(K,Solenoidal Ω)) (f : C(K,Drive Ω d)) (A D : L → ℝ → ℝ)
    (I J : Set ℝ), Cone.Background d d I A → Cone.Background d d J D →
  ∀ G : C(L,Signals c d), (∀ y, ∀ᵐ t ∂time d,
      ⇑(G y t) =ᵐ[Cone.Inlet.ds c] fun r => A y t * φ r + D y t * p r) →
    ∃ B, Realizes dom Y φ X f A G B η ε

theorem relative_bound
    {A B : L → ℝ → ℝ} (hB : Cone.Background d d J B)
    (hz : ∀ y, Pulse.primitive (A y) d = 0)
    (hp : ∀ y t, |Pulse.primitive (A y) t| < η / 2)
    (he : ∀ y, Pulse.primitive (B y) d = Pulse.primitive (A y) d)
    (hc : ∀ y t, |Pulse.primitive (B y) t-Pulse.primitive (A y) t| < η/2) :
    Family L d 0 η B := by
  refine valid_family hB (fun y => (he y).trans (hz y)) ?_
  intro y t
  have h := (abs_add_le (Pulse.primitive (B y) t-Pulse.primitive (A y) t)
    (Pulse.primitive (A y) t)).trans_lt ((add_lt_add (hc y t) (hp y t)).trans_eq (add_halves η))
  rwa [sub_add_cancel] at h

end SingleControl.JointWall
