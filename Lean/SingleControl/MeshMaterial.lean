module
public import SingleControl.MeshTrainTrace
public import SingleControl.MeshRoughLimit
public import SingleControl.CalibrationCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Inputs for subtracting passive packets from a physical mesh -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Passive (pairing)
open SingleControl.Calibration (signedDrift)
variable {E Γ : Set Plane} {dom : Domain (interior E) Γ}
  {c : Arcs (interior E) Γ} {p : Densities c} {Y : H (interior E)}
  {Q : Scalar (interior E) →L[ℝ] Scalar (interior E)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {T Δ γ h C κ R : ℝ}
  {α A₀ : ℝ → ℝ} {g g₀ : Signals c T} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {b₁ b₂ : Fin n → ℝ → ℝ}
  {D₁ : Fin n → ℝ → Scalar (interior E)} {L₁ : Fin n → ℝ → H (interior E)}
  {f : Drive (interior E) T} {x : Solenoidal (interior E)}
  {q : Scalar (interior E)} {l : VelocityInterpolation (interior E) R}
  {r : Fin n → Scalar (interior E)} {U : ℝ → H (interior E)}
  {u : ℝ → X (interior E)} {S : Fin n → ℝ}
  {M N : ℝ → Scalar (interior E) →L[ℝ] H (interior E)}
  {P : V (interior E) T →L[ℝ] Load (interior E) T}

/-- Data of a physical pulse train. The two scalar signals b₁ and b₂
are the wall and velocity coefficients of each signed pulse. -/
structure Material (dom : Domain (interior E) Γ) (c : Arcs (interior E) Γ)
    (Y : H (interior E)) (T Δ γ h C : ℝ) (σ : Fin n → Pulse.Slot)
    (α A₀ : ℝ → ℝ) (g g₀ : Signals c T) (q₁ : Cone.Rough.BoundaryData c)
    (b₁ b₂ : Fin n → ℝ → ℝ) (D₁ : Fin n → ℝ → Scalar (interior E))
    (L₁ : Fin n → ℝ → H (interior E)) : Prop where
  nn : 0 ≤ C
  packed : Pulse.Packed T Δ σ
  schedule : History.Started Finset.univ (begins σ) (ends σ) γ h T
  step : C*h ≤ 1
  radius : ∀ i, (σ i).r ≤ C*h
  mass : ∀ i, (σ i).bound ≤ C*h
  budget : ∀ i, (∫ t in Flux.times (σ i).stop (σ i).r, ‖b₂ i t‖) ≤ C*h
  pulse : ∀ i, Continuous (b₂ i)
  drift : Velocity T C (fun t => A₀ t • Y)
  bounded : ∀ᵐ x ∂volume.restrict (interior E), ‖Y x‖ ≤ C
  wall : InSlots σ b₁
  stream : InSlots σ b₂
  split : ∀ t, α t = A₀ t + total b₂ t
  signals : ∀ᵐ t ∂time T, g t = g₀ t + total b₁ t • q₁
  trace : ∀ i, ∀ t ∈ Flux.times (σ i).stop (σ i).r,
    TracePair (D₁ i t) (L₁ i t) (b₁ i t • pairing dom q₁)
  passive : ∀ i, PassiveFlux (σ i) (D₁ i) (signedDrift (b₂ i) Y (D₁ i) - L₁ i)
  path : ∀ i, ∃ W, TimePacket dom (σ i).r C (σ i).stop (D₁ i) W

/-- Uniform operator bounds for the physical cut. -/
structure PassageBounds (dom : Domain (interior E) Γ)
    (Q : Scalar (interior E) →L[ℝ] Scalar (interior E))
    (σ : Fin n → Pulse.Slot) (D₁ : Fin n → ℝ → Scalar (interior E))
    (h C : ℝ) : Prop where
  contract : ∀ z, ‖Q z‖ ≤ ‖z‖
  displace : ∀ z, ‖Pulse.Cartesian.recover dom (Q z-z)‖ ≤ C*h*‖z‖
  packet : ∀ i, PhysicalBounds dom (σ i).r C (Q (D₁ i (σ i).stop))

end SingleControl.Mesh
