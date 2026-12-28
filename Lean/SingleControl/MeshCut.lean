module
public import SingleControl.MeshJumpSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The calibrated evolution from a sampled physical solution -/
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

variable (m : Material dom c Y T Δ γ h C σ α A₀ g g₀ q₁ b₁ b₂ D₁ L₁)
  (op : PassageBounds dom Q σ D₁ h C)

def Material.cut
    (hl : JumpLaw T u (rate l (wallLoad dom 1 f g) M u) U (ends σ) (jump dom Q r))
    (hb : ∀ i, Before dom Y 0 x f α g Q (ends σ) r U i)
    (hm : Multiplies T (fun t => α t • Y) M)
    (hn : Multiplies T (fun t => A₀ t • Y) N) (hp : Transported P N)
    (hs : Sampled σ D₁ U r S γ h κ) :
    Calibration.Cut dom T Δ γ h κ C σ l (wallLoad dom 1 f g₀) P where
  F := wallLoad dom 1 f g
  u := u
  U := U
  W := vorticity (interior E) U
  M := M
  N := N
  Y := fun t => A₀ t • Y
  V := Y
  α := fun t => α t • Y
  Q := D₁
  L := L₁
  σ := b₂
  old := old σ r D₁
  moved := fun i => Q (old σ r D₁ i)
  incoming := packet σ Q D₁
  S := S
  nn := m.nn
  packed := m.packed
  schedule := m.schedule
  step := m.step
  radius := m.radius
  mass := m.mass
  budget := m.budget
  signal := m.pulse
  nonneg i := (norm_nonneg _).trans (hs.endpoint i)
  sample := hs.estimate
  samples := hs.slot
  displacement := op.sample_move hs m.nn m.schedule.step.le
  packet := op.packet
  outgoing i := by rw [recombine]; exact (hb i).1
  contracted i := (op.contract _).trans (hs.endpoint i)
  law := by rw [recombine_jump]; exact hl
  curl_ae := (vorticity_ae dom hl).symm
  full := hm
  background := hn
  transport := hp
  split := m.split_field
  bounded := m.bounded
  drift := m.drift.measurable
  speed := m.drift.bound
  trace := train_load m.packed m.wall m.trace m.signals f
  passive := m.passive
  path := m.path

end SingleControl.Mesh
