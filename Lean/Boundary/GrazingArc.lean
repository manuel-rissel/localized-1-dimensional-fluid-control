module

public import Boundary.SwitchedGenerator
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Negligible sets of grazing trajectories

A contact with a differentiable arc contributes no area when the velocity
is tangent to the arc. The group law transports the velocity and tangent
by the same spatial derivative. Their dependence makes the planar
Jacobian vanish, so Sard's lemma applies even for an arbitrary set of
contact labels and unbounded times.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.Switched.Generator
open Set Filter MeasureTheory Spatial

variable {X : Plane → Plane} {A : ℝ} {ξ : ℝ → Plane} {J : Set ℝ}

/-- The absolute Jacobian of the flow from an arc is the area spanned
by the initial velocity and the tangent. No choice of orientation or
parametrization is needed. -/
theorem arc_jacobian (g : Generator X A) (t : ℝ) {y : ℝ}
    (hy : DifferentiableAt ℝ ξ y) :
    DifferentiableAt ℝ (fun p : Plane => g.Φ p.1 (ξ p.2)) (t,y) ∧
    |(fderiv ℝ (fun p : Plane => g.Φ p.1 (ξ p.2)) (t,y)).det| =
      |Transit.area (X (ξ y)) (deriv ξ y)| := by
  let F := fun p : Plane => g.Φ p.1 (ξ p.2)
  have hp : DifferentiableAt ℝ (fun p : Plane => (p.1, ξ p.2)) (t,y) :=
    differentiableAt_fst.prodMk (hy.comp (t,y) differentiableAt_snd)
  have hf : DifferentiableAt ℝ F (t,y) := g.joint.differentiableAt.comp (t,y) hp
  let B := fderiv ℝ F (t,y)
  let D := fderiv ℝ (g.Φ t) (ξ y)
  have hs := (g.spatial t (ξ y)).hasFDerivAt
  have ht : B (1,0) = D (X (ξ y)) := by
    have h₁ := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id' (0:ℝ)).const_add t).prodMk (hasDerivAt_const 0 y)) (by simp)
    have hvel := g.curve (ξ y) 0
    rw [g.identity] at hvel
    have h₂ := hs.comp_hasDerivAt_of_eq 0 hvel (g.identity _).symm
    exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun s => g.add t s _))
  have ha : B (0,1) = D (deriv ξ y) := by
    have h₁ := hf.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y t).prodMk (hasDerivAt_id' y))
    exact h₁.unique (hs.comp_hasDerivAt y hy.hasDerivAt)
  have hdet : |LinearMap.det D.toLinearMap| = 1 := g.unit _ _
  refine ⟨hf,?_⟩
  change |LinearMap.det B.toLinearMap| = _
  rw [Transit.det_columns,ht,ha,Transit.area_image,abs_mul,hdet,one_mul]

/-- The union of all trajectories issuing from tangent contacts is null. -/
theorem grazing_null (g : Generator X A) (hξ : ∀ y ∈ J, DifferentiableAt ℝ ξ y) :
    volume ((fun p : Plane => g.Φ p.1 (ξ p.2)) ''
      {p : Plane | p.2 ∈ J ∧ ∃ b : ℝ, X (ξ p.2) = b • deriv ξ p.2}) = 0 := by
  let F := fun p : Plane => g.Φ p.1 (ξ p.2)
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (volume.prod volume)
    (f' := fderiv ℝ F)
  · rintro ⟨t,y⟩ ⟨hy,_⟩
    exact (g.arc_jacobian t (hξ y hy)).1.hasFDerivAt.hasFDerivWithinAt
  · rintro ⟨t,y⟩ ⟨hy,b,hb⟩
    have he : X (ξ y) = b • deriv ξ y := hb
    apply abs_eq_zero.mp
    rw [show |(fderiv ℝ F (t,y)).det| = _ from (g.arc_jacobian t (hξ y hy)).2,he]
    simp [Transit.area]
    ring

/-- A differentiable arc has planar area zero. The auxiliary time
coordinate is ignored, so the first column is identically zero. -/
theorem arc_null (hξ : ∀ y ∈ J, DifferentiableAt ℝ ξ y) :
    volume (ξ '' J) = 0 := by
  let F := fun p : Plane => ξ p.2
  let S : Set Plane := {p | p.2 ∈ J}
  have he : ξ '' J = F '' S := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨(0,y),hy,rfl⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨p.2,hp,rfl⟩
  rw [he]
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (volume.prod volume)
    (f' := fun p => (fderiv ℝ ξ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  · intro p hp
    exact ((hξ p.2 hp).hasFDerivAt.comp p hasFDerivAt_snd).hasFDerivWithinAt
  · intro p _
    change LinearMap.det ((fderiv ℝ ξ p.2).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap = 0
    rw [Transit.det_columns]
    simp [Transit.area]

end LocalizedBoundary.Switched.Generator
