module
public import SingleControl.NearArc
public import SingleControl.PushError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Spatial estimates for the composed comparison velocity -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket
open scoped Topology ContDiff
variable {K K' Ω Γ A : Set Plane} {u v : Plane → ℝ} (Y : Extension.Flow K u)
    (Z : Extension.Flow K' v) {σ R : ℝ}


def sweep (σ t : ℝ) (y : Plane) :=
  base Y σ t y + (σ^3*moment t) • vector (push Y Z (σ*P t) y)

theorem plus_path (σ : ℝ) (x : Plane) : Curve (fun t => plus Y Z σ t x) (sweep Y Z σ) := by
  have hc : ContDiff ℝ 1 accrued := contDiff_one_iff_deriv.mpr
    ⟨fun t => (accrued_deriv t).differentiableAt,by
      simpa only [show deriv accrued = moment from funext (fun t => (accrued_deriv t).deriv)] using
        moment_continuous⟩
  have hb : ContDiff ℝ 1 (fun t => σ * P t) :=
    contDiff_const.mul ((primitive_smooth smooth).of_le (by simp))
  have h : ContDiff ℝ 1 (fun t => plus Y Z σ t x) :=
    (Y.joint.of_le (by simp)).comp (hb.prodMk ((Z.joint.of_le (by simp)).comp
      ((contDiff_const.mul hc).prodMk contDiff_const)))
  refine ⟨h,?_,?_⟩
  · exact ((continuous_const (y := σ)).smul (smooth.continuous.smul
      (vectorEquiv.continuous.comp (Y.smooth.continuous.comp h.continuous)))).add
      (((continuous_const (y := σ^3)).mul moment_continuous).smul (vectorEquiv.continuous.comp
        ((push_smooth Y Z).continuous.comp (hb.continuous.prodMk h.continuous))))
  · intro t
    have hd := vectorEquiv.hasFDerivAt.comp_hasDerivAt t (plus_curve Y Z σ t x)
    rw [map_add,map_smul,map_smul,mul_smul] at hd
    exact hd

theorem sweep_lipschitz (R : ℝ) :
    ∃ L ≥ 0, ∀ σ ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ∀ y ∈ closedBall (0:Plane) R, ∀ x ∈ closedBall (0:Plane) R,
      ‖sweep Y Z σ t y - sweep Y Z σ t x‖ ≤ L * ‖vector y - vector x‖ := by
  have hc := isCompact_Icc (a := (0:ℝ)) (b := 1)
  have hu := isCompact_closedBall (0:Plane) R
  obtain ⟨A,hA⟩ := (vectorEquiv.contDiff.comp Y.smooth).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) hu
  obtain ⟨B,hB⟩ := (vectorEquiv.contDiff.comp (push_smooth Y Z)).contDiffOn.exists_lipschitzOnWith
    (by simp) ((convex_Icc _ _).prod (convex_closedBall _ _)) (hc.prod hu)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn moment_continuous.continuousOn
  obtain ⟨N,hN⟩ := hc.exists_bound_of_continuousOn smooth.continuous.continuousOn
  refine ⟨|N| * A+|M| * B,by positivity,?_⟩
  intro σ hσ t ht y hy x hx
  have hp : P t ∈ Icc (0:ℝ) 1 := (forward ⟨t,ht⟩).property
  have hs : σ * P t ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hσ.1 hp.1,(mul_le_of_le_one_right hσ.1 hp.2).trans hσ.2⟩
  have hb := hB.dist_le_mul (σ*P t,y) ⟨hs,hy⟩ (σ*P t,x) ⟨hs,hx⟩
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at hb
  unfold sweep base
  rw [add_sub_add_comm,← smul_sub,← smul_sub,← smul_sub,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_smul,norm_mul,norm_pow,Real.norm_of_nonneg hσ.1,
    ← dist_eq_norm,← dist_eq_norm]
  exact add_le_add
    ((mul_le_of_le_one_left (by positivity) hσ.2).trans
      ((mul_le_mul ((hN t ht).trans (le_abs_self _)) (hA.dist_le_mul y hy x hx)
        dist_nonneg (abs_nonneg _)).trans (by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (spatial_distance _ _) (by positivity))))
    ((mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hσ.1 hσ.2)).trans
      ((hM t ht).trans (le_abs_self _))) hb dist_nonneg (abs_nonneg _)).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (spatial_distance _ _) (by positivity)))

end SingleControl.Reversal
