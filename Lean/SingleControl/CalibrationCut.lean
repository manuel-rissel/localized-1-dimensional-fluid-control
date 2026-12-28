module
public import SingleControl.CalibrationRateWindow
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedEstimate
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Physical data for a signed train with kicks -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 850000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}


/-- The physical train and its passive packets. The full velocity may
jump and has a rough initial value. The residual estimate is derived
separately from the packet bounds, with a constant independent of the mesh. -/
structure Cut (dom : Domain (interior A) Γ) (T Δ γ h β C : ℝ) (p : ι → Slot)
    (l : VelocityInterpolation (interior A) K) (G : Load (interior A) T)
    (B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T) where
  F : Load (interior A) T
  u : ℝ → X (interior A)
  U : ℝ → H (interior A)
  W : ℝ → Scalar (interior A)
  M : ℝ → Scalar (interior A) →L[ℝ] H (interior A)
  N : ℝ → Scalar (interior A) →L[ℝ] H (interior A)
  Y : ℝ → H (interior A)
  V : H (interior A)
  α : ℝ → H (interior A)
  Q : ι → ℝ → Scalar (interior A)
  L : ι → ℝ → H (interior A)
  σ : ι → ℝ → ℝ
  old : ι → Scalar (interior A)
  moved : ι → Scalar (interior A)
  incoming : ι → Scalar (interior A)
  S : ι → ℝ
  nn : 0 ≤ C
  packed : Packed T Δ p
  schedule : History.Started Finset.univ (begins p) (ends p) γ h T
  step : C*h ≤ 1
  radius : ∀ i, (p i).r ≤ C*h
  mass : ∀ i, (p i).bound ≤ C*h
  budget : ∀ i, (∫ t in times (p i).stop (p i).r, ‖σ i t‖) ≤ C*h
  signal : ∀ i, Continuous (σ i)
  nonneg : ∀ i, 0 ≤ S i
  sample : ∀ i, h*(1+S i)^2 ≤ β*(h +
    ∫ r in History.pre (begins p) γ h i, ‖remainder p Q W r‖^2)
  samples : ∀ i, ∀ᵐ t ∂volume.restrict (times (p i).stop (p i).r), ‖remainder p Q W t‖ ≤ S i
  displacement : ∀ i, ‖recover dom (moved i-old i)‖ ≤ C*h*S i
  packet : ∀ i, PhysicalBounds dom (p i).r C (incoming i)
  outgoing : ∀ i, U (ends p i) = recover dom (moved i + incoming i)
  contracted : ∀ i, ‖moved i‖ ≤ S i
  law : JumpLaw T u (Mesh.rate l F M u) U (ends p) (fun i =>
    recover dom (moved i+incoming i) - recover dom (old i+Q i (p i).stop))
  curl_ae : ∀ᵐ t ∂time T, curl (interior A) (u t) = W t
  full : Multiplies T α M
  background : Multiplies T Y N
  transport : Transported B N
  split : ∀ᵐ t ∂time T, α t = Y t + pulseField p σ t • V
  bounded : ∀ᵐ x ∂volume.restrict (interior A), ‖V x‖ ≤ C
  drift : AEStronglyMeasurable Y (time T)
  speed : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A), ‖Y t x‖ ≤ C
  trace : ∀ᵐ t ∂time T, TracePair (active p Q t) (pulseField p L t) (fun z => F t z-G t z)
  passive : ∀ i, PassiveFlux (p i) (Q i) (signedDrift (σ i) V (Q i) - L i)
  path : ∀ i, ∃ g, TimePacket dom (p i).r C (p i).stop (Q i) g

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

end SingleControl.Calibration
