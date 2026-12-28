module
public import SingleControl.MeshEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Wall load of the signed input -/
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

open SingleControl.Pulse.Cartesian.SlotEnergy
variable {r : Fin n → Scalar Ω} {i : Fin n}
  {σ : Fin n → Pulse.Slot} {γ h Δ : ℝ} {D₁ : Fin n → ℝ → Scalar Ω}
variable {A₀ A₁ : ℝ → ℝ} {ζ₀ ζ₁ : Plane → ℝ}
variable {g₀ : Signals c T} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {b₁ : Fin n → ℝ → ℝ} {L₁ : Fin n → ℝ → H Ω}

open SingleControl.Cone.Passive (pairing)

theorem wall_pair (dom : Domain Ω Γ) (f : Drive Ω T) (g : Signals c T) :
    ∀ᵐ t ∂time T, ∀ w, wallLoad dom 1 f g t w =
      body Ω T f t w + pairing dom (g t) w := by
  let b := wallSignal dom c T g
  let N := wallMap Ω T 1
  filter_upwards [Lp.coeFn_add (body Ω T f) (N b),wallMap_ae 1 b,wallSignal_ae dom g]
    with t ht ha he
  intro w
  have eq : N b t w = 1 * ⟪g t,traceMap dom c (tangent Ω w)⟫_ℝ := by
    refine (ha w).trans (congrArg ((1:ℝ) * ·) ((dual_eval (b t) w).symm.trans ?_))
    exact (congrArg (fun z => dualInput Ω z (tangent Ω w)) he).trans
      (insertion_eq dom (g t) (tangent Ω w))
  change (body Ω T f + N b) t w = _
  refine (congrArg (fun a : X Ω →L[ℝ] ℝ => a w) ht).trans ?_
  exact congrArg (body Ω T f t w + ·) (eq.trans (one_mul _))

theorem wall_difference (dom : Domain Ω Γ) (f : Drive Ω T)
    (hg : ∀ᵐ t ∂time T, g t = g₀ t + A₁ t • q₁) :
    ∀ᵐ t ∂time T, ∀ w, wallLoad dom 1 f g t w - wallLoad dom 1 f g₀ t w =
      A₁ t * pairing dom q₁ w := by
  filter_upwards [wall_pair dom f g,wall_pair dom f g₀,hg] with t ha hb he
  intro w
  refine (congrArg₂ (fun a b : ℝ => a-b) (ha w) (hb w)).trans ?_
  have hp : pairing dom (g t) w = pairing dom (g₀ t) w + A₁ t * pairing dom q₁ w := by
    simp only [Cone.Passive.pairing,he,inner_add_left,real_inner_smul_left]
  exact (congrArg (fun a : ℝ => body Ω T f t w + a -
    (body Ω T f t w + pairing dom (g₀ t) w)) hp).trans (by rw [← add_assoc,add_sub_cancel_left])

end SingleControl.Mesh
