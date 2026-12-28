module
public import SingleControl.Theorems.JointLimitTrace

/-! # Physical meshes with a different wall signal in each slot -/

@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Passive (pairing)
open SingleControl.Calibration (signedDrift)
variable {E Γ : Set Plane} {dom : Domain (interior E) Γ}
  {c : Arcs (interior E) Γ} {p : Densities c} {Y : H (interior E)}
  {Q : Scalar (interior E) →L[ℝ] Scalar (interior E)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {T Δ γ h C κ R : ℝ}
  {α A₀ : ℝ → ℝ} {g g₀ : Signals c T} {q₀ : Cone.Rough.BoundaryData c} {q₁ : Fin n → Cone.Rough.BoundaryData c}
  {b₁ b₂ : Fin n → ℝ → ℝ}
  {D₁ : Fin n → ℝ → Scalar (interior E)} {L₁ : Fin n → ℝ → H (interior E)}
  {f : Drive (interior E) T} {x : Solenoidal (interior E)}
  {q : Scalar (interior E)} {l : VelocityInterpolation (interior E) R}
  {r : Fin n → Scalar (interior E)} {U : ℝ → H (interior E)}
  {u : ℝ → X (interior E)} {S : Fin n → ℝ}
  {M N : ℝ → Scalar (interior E) →L[ℝ] H (interior E)}
  {P : V (interior E) T →L[ℝ] Load (interior E) T}

/-- The wall profile is selected independently in each slot, while the
velocity pulse uses the same field throughout. -/
structure SlotMaterial (dom : Domain (interior E) Γ) (c : Arcs (interior E) Γ)
    (Y : H (interior E)) (T Δ γ h C : ℝ) (σ : Fin n → Pulse.Slot)
    (α A₀ : ℝ → ℝ) (g g₀ : Signals c T) (q₁ : Fin n → Cone.Rough.BoundaryData c)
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
  signals : ∀ᵐ t ∂time T, g t = g₀ t + slotWall b₁ q₁ t
  trace : ∀ i, ∀ t ∈ Flux.times (σ i).stop (σ i).r,
    TracePair (D₁ i t) (L₁ i t) (b₁ i t • pairing dom (q₁ i))
  passive : ∀ i, PassiveFlux (σ i) (D₁ i) (signedDrift (b₂ i) Y (D₁ i) - L₁ i)
  path : ∀ i, ∃ W, TimePacket dom (σ i).r C (σ i).stop (D₁ i) W

variable (m : SlotMaterial dom c Y T Δ γ h C σ α A₀ g g₀ q₁ b₁ b₂ D₁ L₁)
  (op : PassageBounds dom Q σ D₁ h C)

include m in
theorem SlotMaterial.split_field :
    ∀ᵐ t ∂time T, α t • Y = A₀ t • Y + pulseField σ b₂ t • Y := by
  filter_upwards [m.stream.field m.packed] with t ht
  rw [m.split,ht,add_smul]

def SlotMaterial.cut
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
  trace := slot_train_load m.packed m.wall m.trace m.signals f
  passive := m.passive
  path := m.path

end SingleControl.Mesh
