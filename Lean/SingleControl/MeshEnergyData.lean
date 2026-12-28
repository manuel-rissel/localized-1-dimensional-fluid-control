module
public import SingleControl.MeshEnergyGraph
public import SingleControl.MeshEnergyProducts
public import SingleControl.MeshEnergyMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Local physical and passive data for sampling -/
@[expose] public noncomputable section
namespace SingleControl.Mesh.Energy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000

open SingleControl.Cone.Rough (time shift_ae)
open SingleControl.Calibration (signedDrift)
variable {E Γ : Set Plane} {s : Pulse.Slot} {g v T A B C R X : ℝ}
  {dom : Domain (interior E) Γ} {z ψ z₁ : Scalar (interior E)} {V H₀ D₀ D₁ : H (interior E)}
  {a b c : ℝ → ℝ} {W Q Z : ℝ → Scalar (interior E)} {P G L F : ℝ → H (interior E)}
variable {u : Flow}

/-- Assumptions on one interval, before taking the sampling estimate.
The size X bounds the variation, the impulse mass and the force energy. -/
structure Data (dom : Domain (interior E) Γ) (s : Pulse.Slot) (g T A B C X : ℝ)
    (V : H (interior E)) (a b c : ℝ → ℝ) (z z₁ : Scalar (interior E))
    (D₀ D₁ : H (interior E)) (W Q Z : ℝ → Scalar (interior E)) (P G L F : ℝ → H (interior E))
    (u : Flow) : Prop where
  localMotion : Local dom s g V a b c z z₁ D₀ D₁ W F G P
  gap : 0 ≤ g
  start : 0 ≤ origin s g
  finish : s.stop ≤ T
  radius : s.r ≤ 1
  width : 0 ≤ C
  base : 0 ≤ A
  packet : TimePacket dom s.r C s.stop Q u
  passive : PassiveFlux s Q (signedDrift b V Q-L)
  gradient : MemLp L 2 (volume.restrict (Flux.times s.stop s.r))
  homogeneous : ∀ᵐ t ∂volume.restrict (Flux.times s.stop s.r),
    DirichletGraph (Q t-c t • z₁) (L t-c t • D₁)
  wall : Function.support c ⊆ s.window
  stream : Function.support b ⊆ s.window
  pulse : Continuous b
  agrees : EqOn (pre s Q W) Z (Ioo (origin s g) s.stop)
  wind : Wind V
  lift : SmoothLift z D₀ B
  smooth : ContDiff ℝ ∞ a
  amplitude : ∀ t ∈ Icc 0 T, |a t| ≤ A
  background : Cone.Rough.Velocity T C (fun t => a t • V)
  force : MemLp F 2 (time T)
  budget : (∫ t in Flux.times s.stop s.r, ‖b t‖) ≤ X
  variation : (∫ t in Icc (origin s g) s.stop, |deriv a t|) ≤ X
  energy : (∫ t in Icc 0 T, ‖F t‖^2) ≤ X

end SingleControl.Mesh.Energy
