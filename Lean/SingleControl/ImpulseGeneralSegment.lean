module
public import SingleControl.ImpulseGeneralPacket
public import SingleControl.AppendixWallCost
public import SingleControl.MeshEnergyProducts
public import SingleControl.MeshEnergyAdvection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Sampling a general pulse with time-varying wall data -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.Calibration (signedDrift)
open SingleControl.Mesh.Energy (signedAdvection signed_transport cut_sub window_products)
open Planar.FreeControl (sourceMap source_graph lift_derivative continuous_mem)
open SingleControl.AppendixWall (baseCost cost cost_nonneg)
variable {Ω A Γ : Set Plane} {s : Slot} {g T B C R : ℝ} {dom : Domain (interior A) Γ}
  {V : H (interior A)} {a b : ℝ → ℝ} {W Q Z : ℝ → Scalar (interior A)}
  {P G L F : ℝ → H (interior A)} {u : Flow}

/-- The lift and its derivative enter in different norms. Only the integral of
the derivative on this slot and the preceding gap will need to be controlled. -/
structure Background (Ω : Set Plane) (T B : ℝ) (a : ℝ → ℝ) (F : ℝ → H Ω) where
  z : ℝ → Scalar Ω
  D : ℝ → H Ω
  d : ℝ → Scalar Ω
  positive : 0 ≤ B
  control : Continuous a
  amplitude : ∀ t ∈ Icc 0 T, |a t| ≤ B
  value : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ B
  normal : ∀ t ∈ Icc 0 T, ‖D t‖ ≤ B
  lift : ∀ t ∈ Icc 0 T, SmoothLift (z t) (D t) B
  gradient : ContinuousOn D (Icc 0 T)
  speed : ContinuousOn d (Icc 0 T)
  deriv : ∀ t ∈ Icc 0 T, HasDerivAt z (d t) t
  force : MemLp F 2 (time T)
  energy : (∫ t in Icc 0 T, ‖F t‖^2) ≤ B

/-- The strong scalar formulation on the unbroken time interval just before a jump.
The graph expresses the imposed boundary trace by subtracting both lifts. -/
structure Segment (dom : Domain (interior A) Γ) (s : Slot) (g : ℝ)
    (V : H (interior A)) (b : ℝ → ℝ) (Q Z : ℝ → Scalar (interior A))
    (L : ℝ → H (interior A)) (old : Scalar (interior A))
    (r : Background (interior A) T B a F) where
  W : ℝ → Scalar (interior A)
  G : ℝ → H (interior A)
  P : ℝ → H (interior A)
  cont : ContinuousOn W (Icc (origin s g) s.stop)
  diff : MemLp (G ∘ shift s g) 2 (time (span s g))
  graph : ∀ᵐ v ∂time (span s g), let t := shift s g v;
    DirichletGraph (pre s Q W t - r.z t) (diffusion s L G t - r.D t)
  flux : ∀ᵐ v ∂time (span s g), let t := shift s g v;
    Flux.Advects dom (W t) (a t • V) V (b t) (P t)
  square : MemLp ((fun t => P t-G t+turnField (interior A) (F t)) ∘ shift s g) 2 (time (span s g))
  weak : WeakFlux (span s g) (W ∘ shift s g)
    ((fun t => P t-G t+turnField (interior A) (F t)) ∘ shift s g)
  agrees : EqOn (pre s Q W) Z (Ioo (origin s g) s.stop)
  left : pre s Q W s.stop = old

def net (dom : Domain Ω Γ) (s : Slot) (Q : ℝ → Scalar Ω) (V : H Ω)
    (F G P L : ℝ → H Ω) (b : ℝ → ℝ) (d : ℝ → Scalar Ω) (t : ℝ) :=
  signedAdvection s Q V P b t - diffusion s L G t + turnField Ω (F t) - sourceMap dom (d t)

variable {r : Background (interior A) T B a F} {old : Scalar (interior A)}

theorem Segment.balance (m : Segment dom s g V b Q Z L old r)
    (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (hg : 0 ≤ g)
    (hq : PassiveFlux s Q (signedDrift b V Q-L)) :
    MemLp (net dom s Q V F m.G m.P L b r.d ∘ shift s g) 2 (time (span s g)) ∧
    WeakFlux (span s g) ((pre s Q m.W-r.z) ∘ shift s g)
      (net dom s Q V F m.G m.P L b r.d ∘ shift s g) := by
  have hc := (sourceMap dom).comp_memLp' (continuous_mem r.speed)
  have hq' := extend_flux hq (hz.trans (sub_le_self _ hg))
  have h₁ := m.square
  have h₂ := shift_square hz le_rfl (extend_square hq.square s.stop)
  have h₃ := shift_square hz ht hc
  have he : net dom s Q V F m.G m.P L b r.d ∘ shift s g =
      (((fun t => m.P t-m.G t+turnField (interior A) (F t)) ∘ shift s g) -
        SlotEnergy.extend s (signedDrift b V Q-L) ∘ shift s g) -
          (fun t => sourceMap dom (r.d t)) ∘ shift s g := by
    ext1 t
    simp only [Function.comp_apply,net,signedAdvection,diffusion,Pi.sub_apply,cut_sub]
    abel
  rw [he]
  exact ⟨(h₁.sub h₂).sub h₃,(m.weak.sub
    (shift_flux hz le_rfl hg hq' (extend_square hq.square s.stop)) h₁ h₂).sub
    (shift_flux hz ht hg (lift_derivative dom r.speed r.deriv) hc) (h₁.sub h₂) h₃⟩

end SingleControl.ImpulseGeneral
