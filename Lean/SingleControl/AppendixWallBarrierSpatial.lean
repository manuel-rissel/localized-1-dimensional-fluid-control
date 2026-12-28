module
public import SingleControl.AppendixWallBarrierTesting
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Spatial profiles with bounded logarithmic derivative and proportional Laplacian -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Real
variable {Ω Γ : Set Plane} {κ S ρ M α R C : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
  {φ ψ : Plane → ℝ} {x : Plane}

structure Majorant (α : ℝ) (φ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ y, 0 ≤ φ y
  grad : ∀ y, ‖gradient φ y‖ ≤ α * φ y
  lap : ∀ y, divergence (gradient φ) y = α^2 * φ y

theorem Majorant.add (h : Majorant α φ) (g : Majorant α ψ) : Majorant α (φ + ψ) := by
  have hg : gradient (φ + ψ) = gradient φ + gradient ψ := by
    funext y
    change gradMap (fderiv ℝ (φ + ψ) y) = _
    rw [fderiv_add (h.smooth.differentiable (by simp) y)
      (g.smooth.differentiable (by simp) y),map_add]
    rfl
  refine ⟨h.smooth.add g.smooth,fun y => add_nonneg (h.nonneg y) (g.nonneg y),?_,?_⟩
  · intro y
    rw [hg,Pi.add_apply,Pi.add_apply,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (h.grad y) (g.grad y))
  · intro y
    rw [hg,Pi.add_apply,mul_add,← h.lap,← g.lap]
    simp [divergence,fderiv_add ((smooth_gradient h.smooth).differentiable (by simp) y)
      ((smooth_gradient g.smooth).differentiable (by simp) y),Finset.sum_add_distrib]

def rayExp (X : Plane →L[ℝ] ℝ) (c : ℝ) (y : Plane) := exp (X y + c)

theorem ray_deriv (X : Plane →L[ℝ] ℝ) (c : ℝ) (y : Plane) :
    fderiv ℝ (rayExp X c) y = rayExp X c y • X :=
  ((X.hasFDerivAt.add_const c).exp).fderiv

theorem ray_gradient (X : Plane →L[ℝ] ℝ) (c : ℝ) :
    gradient (rayExp X c) = fun y => rayExp X c y • gradMap X := by
  funext y
  change gradMap (fderiv ℝ (rayExp X c) y) = _
  rw [ray_deriv,map_smul]

theorem ray_lap (X : Plane →L[ℝ] ℝ) (c : ℝ) (y : Plane) :
    divergence (gradient (rayExp X c)) y = ‖gradMap X‖ ^ 2 * rayExp X c y := by
  have hd := HasFDerivAt.smul_const
    (((X.hasFDerivAt (x := y)).add_const c).exp) (gradMap X)
  rw [ray_gradient,divergence,PiLp.norm_sq_eq_of_L2]
  simp only [rayExp,hd.fderiv]
  simp [Fin.sum_univ_two,axis]
  ring

theorem ray_majorant (X : Plane →L[ℝ] ℝ) (c : ℝ) (h : ‖gradMap X‖ = α) :
    Majorant α (rayExp X c) := by
  refine ⟨(X.contDiff.add contDiff_const).exp,fun _ => (exp_pos _).le,?_,?_⟩
  · intro y
    rw [ray_gradient,norm_smul,h,rayExp,Real.norm_of_nonneg (exp_pos _).le,mul_comm]
  · intro y
    rw [ray_lap,h]

end SingleControl.AppendixWall
