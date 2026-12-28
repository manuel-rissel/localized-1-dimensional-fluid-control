module
public import SingleControl.MeshMaterial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Splitting and recombining the vorticity at each jump -/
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

def old (σ : Fin n → Pulse.Slot) (r : Fin n → Scalar (interior E))
    (D₁ : Fin n → ℝ → Scalar (interior E)) (i : Fin n) :=
  r i - D₁ i (σ i).stop

def packet (σ : Fin n → Pulse.Slot) (Q : Scalar (interior E) →L[ℝ] Scalar (interior E))
    (D₁ : Fin n → ℝ → Scalar (interior E)) (i : Fin n) :=
  Q (D₁ i (σ i).stop)

theorem recombine (i : Fin n) :
    Q (old σ r D₁ i) + packet σ Q D₁ i = Q (r i) := by
  rw [old,packet,map_sub,sub_add_cancel]

theorem recombine_jump :
    (fun i => Pulse.Cartesian.recover dom (Q (old σ r D₁ i) + packet σ Q D₁ i) -
      Pulse.Cartesian.recover dom (old σ r D₁ i + D₁ i (σ i).stop)) = jump dom Q r := by
  funext i
  rw [recombine,old,sub_add_cancel]
  rfl

/-- The estimates needed from the local energy argument, including the
left value computed before applying the physical passage. -/
structure Sampled (σ : Fin n → Pulse.Slot) (D₁ : Fin n → ℝ → Scalar (interior E))
    (U : ℝ → H (interior E)) (r : Fin n → Scalar (interior E))
    (S : Fin n → ℝ) (γ h κ : ℝ) : Prop where
  estimate : ∀ i, h*(1+S i)^2 ≤ κ*(h + ∫ t in History.pre (begins σ) γ h i,
    ‖remainder σ D₁ (vorticity (interior E) U) t‖^2)
  slot : ∀ i, ∀ᵐ t ∂volume.restrict (Flux.times (σ i).stop (σ i).r),
    ‖remainder σ D₁ (vorticity (interior E) U) t‖ ≤ S i
  endpoint : ∀ i, ‖old σ r D₁ i‖ ≤ S i

variable (m : Material dom c Y T Δ γ h C σ α A₀ g g₀ q₁ b₁ b₂ D₁ L₁)
  (op : PassageBounds dom Q σ D₁ h C)

include m in
theorem Material.split_field :
    ∀ᵐ t ∂time T, α t • Y = A₀ t • Y + pulseField σ b₂ t • Y := by
  filter_upwards [m.stream.field m.packed] with t ht
  rw [m.split,ht,add_smul]

include op in
theorem PassageBounds.sample_move (hs : Sampled σ D₁ U r S γ h κ)
    (hc : 0 ≤ C) (hh : 0 ≤ h) (i : Fin n) :
    ‖Pulse.Cartesian.recover dom (Q (old σ r D₁ i) - old σ r D₁ i)‖ ≤ C*h*S i :=
  (op.displace _).trans (mul_le_mul_of_nonneg_left (hs.endpoint i) (mul_nonneg hc hh))

end SingleControl.Mesh
