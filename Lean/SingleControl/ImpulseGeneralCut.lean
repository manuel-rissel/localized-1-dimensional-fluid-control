module
public import SingleControl.ImpulseGeneralSamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The physical train satisfies the kinetic estimates -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open SingleControl.Calibration (signedDrift Cut)
open SingleControl.Pulse.Cartesian.Motion (Step Moves Thin)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T h γ δ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {p : ι → Slot}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
open SingleControl.Pulse.Cartesian.LocalPath (ResidualCost Fits sampleFactor)
variable {r : Raw dom Y V₀ T γ h B p l G P}

variable {β : ℝ}

def Estimates.toCut (e : Estimates r C) (d : Sampled r β) :
    Cut dom T T γ h β C p l G P where
  F := r.F
  u := r.u
  U := r.U
  W := r.W
  M := r.M
  N := r.N
  Y := fun t => r.a t • V₀
  V := V₀
  α := r.α
  Q := r.Q
  L := r.L
  σ := r.σ
  old := r.old
  moved := r.moved
  incoming := r.incoming
  S := d.S
  nn := r.bg.positive.trans e.width
  packed := r.packed
  schedule := r.schedule
  step := e.small
  radius := e.radius
  mass i := (r.timingOnly i).trans_le (mul_nonneg (r.bg.positive.trans e.width) r.schedule.step.le)
  budget := e.budget
  signal := r.signal
  nonneg := d.nonneg
  sample := d.sample
  samples := d.samples
  displacement i := (e.displacement i).trans (mul_le_mul_of_nonneg_left (d.old i)
    (mul_nonneg (r.bg.positive.trans e.width) r.schedule.step.le))
  packet := e.moved
  outgoing := r.outgoing
  contracted i := ((r.motion i).step.contraction (r.motion i).old_move).trans (d.old i)
  law := r.law
  curl_ae := r.curl_ae
  full := r.full
  background := r.background
  transport := r.transport
  split := r.split
  bounded := r.bounded.mono fun _ hx => hx.trans e.width
  drift := (r.bg.control.smul continuous_const).aestronglyMeasurable
  speed := e.speed
  trace := r.trace
  passive := r.passive
  path i := ⟨_,e.packet i⟩

/-- All ensuing estimates have constants independent of the number or shapes of slots. -/
structure Prepared (q : Cut dom T T γ h β C p l G P) (D L N : ℝ) : Prop where
  control : q.Control D
  width : C ≤ D
  small : D*h ≤ 1
  uniform : (Cut.grid control width small).Controlled L N
  samples : ∀ i, ‖q.old i‖ ≤ q.S i
  left : ∀ i, Tendsto q.Z (𝓝[<] (p i).stop) (𝓝 (q.old i))

structure Ready (r : Raw dom Y V₀ T γ h B p l G P) (β C D L N : ℝ) where
  estimates : Estimates r C
  sampled : Sampled r β
  prepared : Prepared (estimates.toCut sampled) D L N

theorem initial {q : Cut dom T T γ h β C p l G P} (c : q.Control D)
    (hd : C ≤ D) (hs : D*h ≤ 1) :
    (Cut.grid c hd hs).U 0 = q.U 0 := by
  change Calibration.without dom p q.Q q.U 0 = _
  have ht (i) : 0 ∉ (p i).window := fun h => h.1.not_ge (q.packed.afterZero i)
  rw [Calibration.without,active_off ht,map_zero,sub_zero]

end SingleControl.ImpulseGeneral
