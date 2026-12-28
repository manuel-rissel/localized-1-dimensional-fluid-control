module
public import SingleControl.MeshJumpLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Passing to equivalence classes in the jump law -/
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

theorem replace_jet {D D' : ℝ → X Ω →L[ℝ] ℝ} {j : Fin n → H Ω}
    (h : JumpLaw T u D U τ j) (he : v =ᵐ[time T] u) (hr : D' =ᵐ[time T] D) :
    JumpLaw T v D' U τ j := by
  refine ⟨h.graph.ae_eq he.symm,?_,h.positive,h.separate,h.tangent,h.jumps,?_,?_⟩
  · rw [memLp_congr_ae hr]
    exact h.load
  · exact h.agrees.trans (he.mono fun _ h' => congrArg (val Ω) h'.symm)
  intro t ht z
  have he' : (fun r => D' r z) =ᵐ[time T] fun r => D r z :=
    hr.mono fun _ h' => congrArg (fun q => q z) h'
  rw [h.law t ht z,interval_congr he' ht]

theorem Balance.toJump {r : Fin n → Scalar Ω}
    (b : Balance l D₀ M 0 u U x.val y τ (jump dom Q r))
    (hp : Transported P M) (ht : StrictMono τ) (hi : ∀ i, τ i ∈ Ioo 0 T) :
    ∃ v : V Ω T, JumpLaw T v (rhs l 1 v (D₀+P v)) U τ (jump dom Q r) := by
  let v : V Ω T := b.graph.toLp u
  have hv : ⇑v =ᵐ[time T] u := b.graph.coeFn_toLp
  refine ⟨v,replace_jet (b.raw ht hi) hv ?_⟩
  exact (rate_ae l D₀ hp v).trans (hv.mono fun _ hv => rate_congr hv)

end SingleControl.Mesh
