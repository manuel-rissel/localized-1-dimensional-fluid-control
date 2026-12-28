module
public import SingleControl.ImpulseGeneralSlice
public import SingleControl.CalibrationDenseSamples
public import SingleControl.MeshSlice
public import SingleControl.AppendixWallImpulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Raw pulses and partial transports -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open SingleControl.Calibration (signedDrift Cut)
open SingleControl.Pulse.Cartesian.Motion (Step Moves Thin)

/-- A slot stores only its radius and end time. In particular, no cancellation
of the independently chosen signal is imposed. -/
def timing (e : ℝ) {ρ : ℝ} (hr : 0 < ρ) : Slot :=
  ⟨0,⟨contDiff_const,by simp,by simp [Pulse.primitive]⟩,0,ρ,hr,e⟩

theorem timing_mass {ρ : ℝ} (hr : 0 < ρ) (e : ℝ) : (timing e hr).bound = 0 := by
  simp [timing,Slot.bound]

/-- Partial bijection and its action on the two summands of the incoming state. -/
structure Passage (A : Set Plane) (B h ρ : ℝ) (old moved incoming : Scalar (interior A))
    (u : Plane → ℝ) where
  S : Set Plane
  D : Set Plane
  F : Plane → Plane
  inverse : Plane → Plane
  step : Step (interior A) S D F (B*h)
  thin : Thin (interior A) S (B*h)
  scale : h ≤ B*ρ ∨ ∀ x ∈ S, F x = x
  left : LeftInvOn inverse F S
  right : RightInvOn inverse F D
  targets : MapsTo F S D
  back : MapsTo inverse D S
  old_move : Moves S D F old moved
  packet_move : ⇑incoming =ᵐ[volume.restrict (interior A)] D.indicator (u ∘ inverse)

section
variable {A : Set Plane} {B h : ℝ}

theorem Passage.relocated {old moved incoming : Scalar (interior A)} {u : Plane → ℝ}
    {ρ : ℝ} (a : Passage A B h ρ old moved incoming u) (hr : 0 < ρ) (hB : 0 ≤ B) :
    Relocated A u (B^2*ρ) incoming := by
  refine Relocated.zero_extension a.D a.inverse (a.back.mono_right a.step.survivors)
    a.packet_move ?_
  intro x hx
  have he := a.right hx
  rw [dist_comm]
  have hs := a.back hx
  rcases a.scale with hh|hh
  · have ht := a.step.small _ hs
    rw [he] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_left hh hB).trans_eq (by ring))
  · have ht : a.inverse x = x := (hh _ hs).symm.trans he
    rw [ht,dist_self]
    positivity

end

def unitSignal (s : Slot) (b : ℝ → ℝ) (t : ℝ) := s.r * b (clock s.stop s.r t)

variable {A Γ : Set Plane} {K : ℝ} {ι : Type} [Fintype ι]

/-- Physical data on a mesh. The velocity test equation is the full one, before
subtraction, and the scalar equation on every enlarged slot runs to its left limit.
The only time variation bound on the smooth wall lift is local. -/
structure Raw (dom : Domain (interior A) Γ) (Y : Plane → Plane) (V₀ : H (interior A))
    (T γ h B : ℝ) (p : ι → Slot) (l : VelocityInterpolation (interior A) K)
    (G : Load (interior A) T) (P : V (interior A) T →L[ℝ] Load (interior A) T) where
  F : Load (interior A) T
  body : ℝ → H (interior A)
  a : ℝ → ℝ
  bg : Background (interior A) T B a body
  u : ℝ → X (interior A)
  U : ℝ → H (interior A)
  W : ℝ → Scalar (interior A)
  M : ℝ → Scalar (interior A) →L[ℝ] H (interior A)
  N : ℝ → Scalar (interior A) →L[ℝ] H (interior A)
  α : ℝ → H (interior A)
  Q : ι → ℝ → Scalar (interior A)
  L : ι → ℝ → H (interior A)
  σ : ι → ℝ → ℝ
  flow : ι → Flow
  old : ι → Scalar (interior A)
  moved : ι → Scalar (interior A)
  incoming : ι → Scalar (interior A)
  field : ⇑V₀ =ᵐ[volume.restrict (interior A)] fun x => vector (Y x)
  forcing : ∀ᵐ t ∂time T, ∀ z : X (interior A), G t z = ⟪val (interior A) z,body t⟫_ℝ +
    (⟪val (interior A) z,turnField (interior A) (bg.D t)⟫_ℝ + ⟪curl (interior A) z,bg.z t⟫_ℝ)
  packed : Packed T T p
  schedule : History.Started Finset.univ (begins p) (ends p) γ h T
  radius : ∀ i, (p i).r ≤ B*h
  timingOnly : ∀ i, (p i).bound = 0
  signal : ∀ i, Continuous (σ i)
  support : ∀ i, Function.support (σ i) ⊆ (p i).window
  path : ∀ i, Source A Y B (p i).r (p i).stop (unitSignal (p i) (σ i)) (flow i)
  represents : ∀ i, ∀ t ∈ Flux.times (p i).stop (p i).r,
    ⇑(Q i t) =ᵐ[volume.restrict (interior A)] flow i t
  motion : ∀ i, Passage A B h (p i).r (old i) (moved i) (incoming i) (flow i (p i).stop)
  outgoing : ∀ i, U (ends p i) = recover dom (moved i + incoming i)
  law : JumpLaw T u (Mesh.rate l F M u) U (ends p) (fun i =>
    recover dom (moved i+incoming i) - recover dom (old i+Q i (p i).stop))
  curl_ae : ∀ᵐ t ∂time T, curl (interior A) (u t) = W t
  full : Multiplies T α M
  background : Multiplies T (fun t => a t • V₀) N
  transport : Transported P N
  split : ∀ᵐ t ∂time T, α t = a t • V₀ + pulseField p σ t • V₀
  wind : Wind V₀
  bounded : ∀ᵐ x ∂volume.restrict (interior A), ‖V₀ x‖ ≤ B
  speed : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A), ‖(a t • V₀ : H (interior A)) x‖ ≤ B
  trace : ∀ᵐ t ∂time T, TracePair (active p Q t) (pulseField p L t) (fun z => F t z-G t z)
  passive : ∀ i, PassiveFlux (p i) (Q i) (signedDrift (σ i) V₀ (Q i) - L i)
  gradient : ∀ i, MemLp (L i) 2 (volume.restrict (Flux.times (p i).stop (p i).r))
  segment : ∀ i, Segment dom (p i) (γ*h) V₀ (σ i) (Q i) (remainder p Q W) (L i) (old i) bg
  variation : ∀ i, (∫ t in Icc (origin (p i) (γ*h)) (p i).stop, ‖bg.d t‖) ≤ B

end SingleControl.ImpulseGeneral
