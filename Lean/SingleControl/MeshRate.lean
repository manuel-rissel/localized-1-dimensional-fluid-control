module
public import SingleControl.MeshRealization
public import SingleControl.PulseJumpEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local right hand side on the global clock -/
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

open SingleControl.Pulse.Cartesian
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

/-- A pointwise version of the physical right hand side. It can be
evaluated before gluing the jets into one global L² class. -/
def rate (l : VelocityInterpolation Ω R) (D₀ : Load Ω T)
    (M : ℝ → Scalar Ω →L[ℝ] H Ω) (u : ℝ → X Ω) (t : ℝ) : X Ω →L[ℝ] ℝ :=
  velocityRHS l 1 0 u t + (D₀ t + -testPair (val Ω) (turnField Ω (M t (curl Ω (u t)))))

theorem rate_congr (h : u s = v s) :
    rate l D₀ M u s = rate l D₀ M v s := by simp only [rate,velocityRHS,h]

theorem rate_ae (l : VelocityInterpolation Ω R) (D₀ : Load Ω T)
    (hp : Transported P M) (v : V Ω T) :
    rhs l 1 v (D₀ + P v) =ᵐ[time T] rate l D₀ M v := by
  filter_upwards [hp v,Lp.coeFn_add D₀ (P v)] with t h₁ h₂
  have he : P v t = -testPair (val Ω) (turnField Ω (M t (curl Ω (v t)))) :=
    ContinuousLinearMap.ext (fun z => h₁ z)
  rw [rhs,Pi.add_apply,h₂,Pi.add_apply,he]
  rfl

theorem rate_shift {D₁ : Load Ω d} (hD : ⇑D₁ =ᵐ[time d] fun t => D₀ (a+t))
    (l : VelocityInterpolation Ω R) (M : ℝ → Scalar Ω →L[ℝ] H Ω) (v : ℝ → X Ω) :
    rate l D₁ (fun t => M (a+t)) v =ᵐ[time d]
      fun t => rate l D₀ M (fun s => v (s-a)) (a+t) := by
  filter_upwards [hD] with t ht
  simp only [rate,velocityRHS,ht,add_sub_cancel_left,Pi.zero_apply]

theorem unshift (a b : ℝ) :
    MeasurePreserving (fun t => t-a) (volume.restrict (Icc a b)) (time (b-a)) := by
  let E : ℝ ≃ᵐ ℝ := ⟨⟨fun t => a+t,fun t => t-a,fun _ => add_sub_cancel_left _ _,
    fun _ => add_sub_cancel _ _⟩,measurable_const.add measurable_id,
    measurable_id.sub measurable_const⟩
  exact MeasurePreserving.symm E (EnergyVelocity.restart_measure a b)

end SingleControl.Mesh
