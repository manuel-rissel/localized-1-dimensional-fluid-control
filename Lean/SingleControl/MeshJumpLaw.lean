module
public import SingleControl.MeshIntegrate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Velocity equation with physical jump sizes at the prescribed times -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

variable {r : Fin n → Scalar Ω}

theorem Balance.raw (b : Balance l D₀ M 0 u U x.val y τ (jump dom Q r))
    (ht : StrictMono τ) (hi : ∀ i, τ i ∈ Ioo 0 T) :
    JumpLaw T u (rate l D₀ M u) U τ (jump dom Q r) := by
  refine ⟨b.graph,b.load,fun i => (hi i).1,ht.injective,b.tangent,?_,b.agrees,?_⟩
  · intro i
    exact (Solenoidal Ω).sub_mem (recover dom (Q (r i))).property (recover dom (r i)).property
  intro t ht' z
  rw [b.equation _ ht',b.start,arrived,Finset.sum_filter]
  rw [add_comm (⟪val Ω z,x.val⟫_ℝ),add_assoc]

end SingleControl.Mesh
