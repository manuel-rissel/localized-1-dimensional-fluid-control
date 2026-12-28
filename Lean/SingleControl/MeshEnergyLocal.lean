module
public import SingleControl.MeshFluxShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Strong vorticity on the gap and the following pulse -/
@[expose] public noncomputable section
namespace SingleControl.Mesh.Energy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000

open SingleControl.Cone.Rough (time shift_ae)
open SingleControl.Calibration (signedDrift)
variable {Ω Γ : Set Plane} {s : Pulse.Slot} {g v T A B C R X : ℝ}
  {dom : Domain Ω Γ} {z ψ z₁ : Scalar Ω} {V H₀ D₀ D₁ : H Ω}
  {a b c : ℝ → ℝ} {W Q Z : ℝ → Scalar Ω} {P G L F : ℝ → H Ω}

/-- Strong solution in absolute time. Only the interval from the start
of the gap to the left endpoint of the jump enters these conditions. -/
structure Local (dom : Domain Ω Γ) (s : Pulse.Slot) (g : ℝ) (V : H Ω)
    (a b c : ℝ → ℝ) (z z₁ : Scalar Ω) (D₀ D₁ : H Ω)
    (W : ℝ → Scalar Ω) (F G P : ℝ → H Ω) : Prop where
  cont : ContinuousOn W (Icc (origin s g) s.stop)
  diff : MemLp (G ∘ shift s g) 2 (time (span s g))
  graph : ∀ᵐ r ∂time (span s g), let t := shift s g r;
    DirichletGraph (W t - a t • z - c t • z₁) (G t - a t • D₀ - c t • D₁)
  flux : ∀ᵐ r ∂time (span s g), let t := shift s g r;
    Flux.Advects dom (W t) (a t • V) V (b t) (P t)
  square : MemLp ((fun t => P t-G t+turnField Ω (F t)) ∘ shift s g) 2 (time (span s g))
  weak : WeakFlux (span s g) (W ∘ shift s g)
    ((fun t => P t-G t+turnField Ω (F t)) ∘ shift s g)

theorem flux_split {x : Scalar Ω} {p : H Ω} {α a b : ℝ}
    (h : ∀ᵐ y ∂volume.restrict Ω,
      p y = x y • (recover dom x y + (α • V : H Ω) y)) (he : α = a+b) :
    Flux.Advects dom x (a • V) V b p := by
  subst α
  rw [add_smul] at h
  filter_upwards [h,Lp.coeFn_add (a • V) (b • V),Lp.coeFn_smul b V] with y hy h₁ h₂
  rw [hy,h₁,Pi.add_apply,h₂,Pi.smul_apply,add_assoc]

end SingleControl.Mesh.Energy
