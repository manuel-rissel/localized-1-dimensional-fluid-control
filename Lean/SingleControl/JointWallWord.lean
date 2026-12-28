module
public import SingleControl.JointWallShort
public import SingleControl.JointWallRealization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The strong approximation required just before the final negative cut -/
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


/-- Common controls with small primitive and zero total integral.
The comparison tests the actual vorticity through a fixed contraction
S. Only the part surviving the last cut needs to be controlled. -/
def Before (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (S R : Scalar Ω → Scalar Ω) : Prop :=
  ∀ (T a d η ε : ℝ), 0 < a → 0 < d → a+d ≤ T → 0 < η → 0 < ε →
    ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
      ∀ (X : C(K,Scalar Ω)) (f : C(K,Drive Ω T)),
        ∃ s ∈ Ico 0 d, ∃ α, Admissible (a+s) a η α ∧
          ∃ Z : C(K,Scalar Ω), ∀ k, Acts dom c Y φ a (a+s) (f k) α
            (recover dom (X k)) (Z k) ∧ ‖S (Z k) - R (X k)‖ < ε


/-- The intermediate words preceding a negative normal passage. -/
def Words (dom : Domain Ω Γ) (u : Cut.OutwardLift m Y) (φ : ℝ → ℝ)
    (E W : Set Plane) (hu : IsOpen W) (hd : Disjoint W (frontier Ω ∩ E)) : Prop :=
  ∀ (L : ℝ) (hL : 0 < L) (v : Plane → Plane)
    (hv : Cut.Word u.flow Ω E W L v),
    Before dom c Y φ ((Cut.last u.flow dom.isOpen L hL.le).operator dom.isOpen)
      ((Cut.cutWord u.flow dom hu hd hL.le hv).operator dom.isOpen)

end SingleControl.JointWall
