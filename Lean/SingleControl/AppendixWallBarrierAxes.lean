module
public import SingleControl.AppendixWallBarrierSpatial
public import Mathlib.Tactic.Linarith

/-! # Four coordinate exponentials dominating all remote boundary data -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Real
variable {Ω Γ : Set Plane} {κ S ρ M α R C : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
  {φ ψ : Plane → ℝ} {x : Plane}

private theorem pair (u : Plane →L[ℝ] ℝ) (hu : ‖gradMap u‖ = 1)
    (h : 0 ≤ α) (x : Plane) (R : ℝ) :
    ∃ φ, Majorant α φ ∧ φ x = 2 * exp (-(α*R/2)) ∧
      ∀ y, R/2 ≤ |u y - u x| → 1 ≤ φ y := by
  let A := α • u
  have ha : ‖gradMap A‖ = α := by
    rw [show A = α • u from rfl,map_smul,norm_smul,hu,mul_one,Real.norm_of_nonneg h]
  let P := rayExp A (-A x - α * R / 2)
  let Q := rayExp (-A) (A x - α * R / 2)
  have hp : Majorant α P := ray_majorant _ _ ha
  have hq : Majorant α Q := ray_majorant _ _ (by rw [map_neg,norm_neg,ha])
  refine ⟨P+Q,hp.add hq,?_,fun y hy => ?_⟩
  · simp only [Pi.add_apply,P,Q,rayExp,neg_apply]
    rw [show A x + (-A x - α*R/2) = -(α*R/2) by ring,
      show -A x + (A x - α*R/2) = -(α*R/2) by ring,two_mul]
  · rcases le_abs.mp hy with hy|hy
    · refine le_add_of_le_of_nonneg (one_le_exp_iff.mpr ?_) (hq.nonneg y)
      simp only [A,smul_apply,smul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left hy h]
    · refine le_add_of_nonneg_of_le (hp.nonneg y) (one_le_exp_iff.mpr ?_)
      simp only [A,neg_apply,smul_apply,smul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left hy h]

private theorem coordinate {y x : Plane} (hd : R ≤ ‖vector y - vector x‖) :
    R/2 ≤ |y.1-x.1| ∨ R/2 ≤ |y.2-x.2| := by
  have h : ‖vector y - vector x‖ ≤ |y.1-x.1| + |y.2-x.2| := by
    rw [← vectorEquiv_apply,← vectorEquiv_apply,← map_sub,vectorEquiv_apply,vector]
    exact (norm_add_le _ _).trans_eq (by simp [norm_smul])
  by_contra! hn
  linarith only [hn.1,hn.2,h,hd]

theorem four_axes (h : 0 ≤ α) (x : Plane) (R : ℝ) :
    ∃ φ, Majorant α φ ∧ φ x = 4 * exp (-(α*R/2)) ∧
      ∀ y, R ≤ ‖vector y - vector x‖ → 1 ≤ φ y := by
  have hf : ‖gradMap (ContinuousLinearMap.fst ℝ ℝ ℝ)‖ = (1:ℝ) := by
    apply sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp
    simp [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  have hg : ‖gradMap (ContinuousLinearMap.snd ℝ ℝ ℝ)‖ = (1:ℝ) := by
    apply sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp
    simp [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  obtain ⟨p,hp,h₁,h₁'⟩ := pair _ hf h x R
  obtain ⟨q,hq,h₂,h₂'⟩ := pair _ hg h x R
  refine ⟨p+q,hp.add hq,?_,fun y hy => ?_⟩
  · rw [Pi.add_apply,h₁,h₂]
    ring
  rcases coordinate hy with h|h
  · exact le_add_of_le_of_nonneg (h₁' y h) (hq.nonneg y)
  · exact le_add_of_nonneg_of_le (hp.nonneg y) (h₂' y h)

end SingleControl.AppendixWall
