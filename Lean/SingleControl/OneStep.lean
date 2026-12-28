module
public import SingleControl.Accumulation
public import SingleControl.SquareFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Consistency of concatenations of small motions -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open Set LocalizedBoundary LocalizedBoundary.Spatial Metric
open scoped ContDiff

variable {V W : Plane → Plane} {R M N L δ s : ℝ}

def Consistent (u : Plane → ℝ → Plane) (V : Plane → Plane) (R M : ℝ) :=
  ∀ x ∈ closedBall (0:Plane) R, ∀ s ∈ Icc (0:ℝ) 1,
    ‖u x s - (x + s^2 • V x)‖ ≤ M * s^3

theorem one_step {u v : Plane → ℝ → Plane}
    (hu : Consistent u V R M) (hv : Consistent v W R N)
    {x y : Plane} (hx : x ∈ closedBall (0:Plane) R) (hy : y ∈ closedBall (0:Plane) R)
    (hl : dist (V x) (V y) ≤ L * dist x y) (hδ : dist (V y) (W y) ≤ δ)
    (hs : s ∈ Icc (0:ℝ) 1) : dist (u x s) (v y s) ≤
      (1+s^2*L) * dist x y + s^2 * (δ+(M+N)*s) := by
  have h₁ := hu x hx s hs
  have h₂ := hv y hy s hs
  rw [← dist_eq_norm] at h₁ h₂
  have h₃ : dist (x+s^2 • V x) (y+s^2 • W y) ≤
      dist x y + s^2 * (L*dist x y + δ) := by
    apply (dist_add_add_le _ _ _ _).trans
    rw [dist_eq_norm (s^2 • V x),← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg s),← dist_eq_norm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((dist_triangle _ _ _).trans (add_le_add hl hδ)) (sq_nonneg _))
  apply (dist_triangle4 _ (x+s^2 • V x) (y+s^2 • W y) _).trans
  rw [dist_comm _ (v y s)]
  linarith

theorem word_data {K : Set Plane} {ψ : Plane → ℝ} (g : Extension.Flow K ψ)
    {D : Set Plane} {φ : Plane → ℝ} (h : Extension.Flow D φ) (R : ℝ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      Consistent (word g h) (commutator g.Z h.Z) R M ∧
      ∀ x ∈ closedBall (0:Plane) R, ∀ y ∈ closedBall (0:Plane) R,
        dist (commutator g.Z h.Z x) (commutator g.Z h.Z y) ≤ L * dist x y := by
  obtain ⟨M,hM,hu⟩ := four_legs g h (isCompact_closedBall 0 R)
  obtain ⟨L,hL⟩ := (smooth_commutator g h).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0:Plane) R) (isCompact_closedBall _ _)
  exact ⟨M,L,hM,L.coe_nonneg,hu,fun _ hx _ hy => hL.dist_le_mul _ hx _ hy⟩

end SingleControl.Bracket
