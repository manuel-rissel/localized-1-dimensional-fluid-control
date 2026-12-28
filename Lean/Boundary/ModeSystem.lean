module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.GalerkinForcing
public import Boundary.GalerkinInterpolation

/-!
# Finite velocity spaces

A mode system contains an isometric realization of the retained modes in
the physical velocity space and their H¹ representatives. The identities
below specify the two bilinear and trilinear terms before testing in time.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory FlowAnalysis.FiniteGalerkinODE
open scoped InnerProductSpace

variable {Ω : Set Plane} {K : ℝ}

def convectionForm (l : VelocityInterpolation Ω K) (u v w : X Ω) : ℝ :=
  -(∑ j : Fin 2, ⟪w.val j.succ,l.row j u v⟫_ℝ)

def SkewTransport (l : VelocityInterpolation Ω K) : Prop :=
  ∀ u v w : X Ω, convectionForm l u v w = -convectionForm l u w v

structure ModeSystem {Γ : Set Plane} (h : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ) (s : Finset m.ι) where
  j : EuclideanSpace ℝ (↥s) →ₗᵢ[ℝ] H Ω
  jet : EuclideanSpace ℝ (↥s) →L[ℝ] X Ω
  system : VariationalGalerkinSystem (EuclideanSpace ℝ (↥s))
  value : ∀ u, val Ω (jet u) = j u
  contains : ∀ i ∈ s, ∃ w, jet w = h.modeJet m i
  omitted : ∀ i ∉ s, ∀ u, ⟪(m.velocity i).val,j u⟫_ℝ = 0
  diffusion : ∀ u v, system.diffusion u v = ν * ⟪curl Ω (jet v),curl Ω (jet u)⟫_ℝ
  convection : ∀ u v w, system.convection u v w = convectionForm l (jet u) (jet v) (jet w)

end LocalizedBoundary
