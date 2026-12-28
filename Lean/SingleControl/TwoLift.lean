module
public import SingleControl.ConeHeatRead
public import Boundary.FeedbackSolve
public import SingleControl.InjectLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Vorticity on a single interval with two independent wall traces -/
@[expose] public noncomputable section
namespace SingleControl.TwoLift
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {h : Domain Ω Γ}
  {T : ℝ} {Y : H Ω} {x : Scalar Ω} {F G P J D : ℝ → H Ω}
  {α a b : ℝ → ℝ} {W Z : ℝ → Scalar Ω} {z₀ z₁ : Scalar Ω} {D₀ D₁ : H Ω}
  {ζ₀ ζ₁ : Plane → ℝ} {g : Signals c T}


/-- On the full closed interval the two lifted vorticities and the normal
velocity can have independent amplitudes. The total field satisfies
the physical flux balance. Its homogeneous part has zero trace. -/
structure Motion (h : Domain Ω Γ) (Y : H Ω) (T : ℝ) (x : Scalar Ω)
    (F : ℝ → H Ω) (α a b : ℝ → ℝ) (z₀ z₁ : Scalar Ω) (D₀ D₁ : H Ω)
    (W : ℝ → Scalar Ω) (G P : ℝ → H Ω) : Prop where
  initial : W 0 = x
  continuous : ContinuousOn W (Icc 0 T)
  diff : MemLp G 2 (time T)
  graph : ∀ᵐ t ∂time T, DirichletGraph (W t - a t • z₀ - b t • z₁)
    (G t - a t • D₀ - b t • D₁)
  advects : ∀ᵐ t ∂time T, ∀ᵐ y ∂volume.restrict Ω,
    P t y = W t y • (recover h (W t) y + (α t • Y : H Ω) y)
  square : MemLp (fun t => P t - G t + turnField Ω (F t)) 2 (time T)
  equation : WeakFlux T W (fun t => P t - G t + turnField Ω (F t))

/-- The wall signal is prescribed in the same arclength coordinates as
the effective problem. No linear independence or sign is assumed. -/
def PairTrace (c : Arcs Ω Γ) (ζ₀ ζ₁ : Plane → ℝ) (a b : ℝ → ℝ)
    (g : Signals c T) : Prop :=
  ∀ᵐ t ∂time T, ⇑(g t) =ᵐ[Cone.Inlet.ds c]
    fun y => a t * ζ₀ (c.ξ y) + b t * ζ₁ (c.ξ y)

end SingleControl.TwoLift
