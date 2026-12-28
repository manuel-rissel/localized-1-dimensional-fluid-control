module
public import Boundary.CurlEnergy
public import Boundary.TimeRestart
public import Boundary.EnergySegment
public import Boundary.Interpolation

/-!
# Continuous vorticity paths

The strong representative has the same velocity at every time. Its
vorticity satisfies the scalar equation with a square integrable flux.
This formulation also applies on any interval after a strong restart.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

structure CurlPath {Ω : Set Plane} {ν T : ℝ} {x : H Ω} {F : ℝ → H Ω}
    (a : EnergyVelocity Ω ν T x F) where
  z : ℝ → Scalar Ω
  G : ℝ → H Ω
  continuous : ContinuousOn z (Icc 0 T)
  value : ∀ t ∈ Icc 0 T, ∀ v : X Ω, val Ω v = a.U t → curl Ω v = z t
  strong : ∀ t ∈ Icc 0 T, ∃ v : X Ω, val Ω v = a.U t
  agrees : z =ᵐ[volume.restrict (Icc (0:ℝ) T)] fun t => curl Ω (a.w t)
  gradient : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), DirichletGraph (z t) (G t)
  dissipation : MemLp G 2 (volume.restrict (Icc (0:ℝ) T))
  flux : MemLp (fun t => curlFlux ν (a.w t) (G t) (F t)) 2
    (volume.restrict (Icc (0:ℝ) T))
  equation : WeakFlux T z (fun t => curlFlux ν (a.w t) (G t) (F t))

def StrongEvolution (Ω : Set Plane) (ν : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (x : X Ω) (F : ℝ → H Ω), MemLp F 2 (volume.restrict (Icc 0 T)) →
    ∀ a : EnergyVelocity Ω ν T (val Ω x) F, Nonempty (CurlPath a)

end LocalizedBoundary
