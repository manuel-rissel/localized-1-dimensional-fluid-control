module
public import Boundary.ScalarSegment
public import Boundary.UnconditionalLifts

/-!
# Smooth background velocities

An ambient representative identifies all three entries of the Sobolev
jet. This permits moving the derivatives in mixed stresses onto the
background or the unknown tangent velocity.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory
open scoped ContDiff InnerProductSpace

variable {Ω Γ : Set Plane}

structure Background (Ω : Set Plane) where
  j : H1 Ω
  V : Plane → Vec
  smooth : ContDiff ℝ ∞ V
  value : ⇑(j.val 0) =ᵐ[volume.restrict Ω] V
  grad : ∀ i : Fin 2, ⇑(j.val i.succ) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ V x (axis i)

def forcePair (v : H Ω) (φ : Plane → Vec) : ℝ :=
  ∫ x in Ω, ⟪v x,φ x⟫_ℝ

def stressPair (v w : H Ω) (φ : Plane → Vec) : ℝ :=
  ∑ i : Fin 2, ∫ x in Ω, v x i * ⟪w x, fderiv ℝ φ x (axis i)⟫_ℝ

def viscousPair (j : Jet Ω) (φ : Plane → Vec) : ℝ :=
  ∑ i : Fin 2, ∫ x in Ω, ⟪j i.succ x, fderiv ℝ φ x (axis i)⟫_ℝ

end LocalizedBoundary
