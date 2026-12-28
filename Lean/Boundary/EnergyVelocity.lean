module
public import Boundary.VelocityRHS

/-!
# The variational velocity on a free interval

The normal trace is homogeneous. The prescribed body force remains in the
equation. The interpolation constant used to construct the stress is immaterial.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

structure EnergyVelocity (Ω : Set Plane) (ν T : ℝ) (x : H Ω) (F : ℝ → H Ω) where
  U : ℝ → H Ω
  w : ℝ → X Ω
  continuous : ContinuousOn U (Icc 0 T)
  initial : U 0 = x
  tangent : ∀ t ∈ Icc 0 T, U t ∈ Solenoidal Ω
  energy : MemLp w 2 (volume.restrict (Icc (0:ℝ) T))
  agrees : U =ᵐ[volume.restrict (Icc (0:ℝ) T)] fun t => val Ω (w t)
  equation : ∀ {K : ℝ} (l : VelocityInterpolation Ω K), ∀ t ∈ Icc 0 T, ∀ v : X Ω,
    ⟪val Ω v,U t⟫_ℝ = ⟪val Ω v,x⟫_ℝ + ∫ r in (0:ℝ)..t, velocityRHS l ν F w r v

variable {x : H Ω} {F : ℝ → H Ω}

theorem EnergyVelocity.dual (a : EnergyVelocity Ω ν T x F) (l : VelocityInterpolation Ω K)
    (hf : MemLp F 2 τ) : MemLp (velocityRHS l ν F a.w) 2 τ := by
  obtain ⟨E,hE⟩ := isCompact_Icc.exists_bound_of_continuousOn a.continuous
  apply velocityRHS_memLp l ν a.energy hf (E := E)
  filter_upwards [a.agrees,ae_restrict_mem measurableSet_Icc] with t ht ht'
  rw [← ht]
  exact hE t ht'

end LocalizedBoundary
