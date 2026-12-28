module

public import Boundary.LayerDefs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A smooth radial kernel of mass one

For a function of the squared Euclidean radius, the two cross derivatives
of the coordinate-weighted kernels have the same factor 2 x₁ x₂.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory
open scoped ContDiff

private def radiusSquared (y : Plane) : ℝ := y.1 * y.1 + y.2 * y.2

private theorem radial_symmetry (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (i j : Fin 2) (y : Plane) :
    fderiv ℝ (fun z => planeCoord i z * g (radiusSquared z)) y (axis j) =
    fderiv ℝ (fun z => planeCoord j z * g (radiusSquared z)) y (axis i) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := y)
  have hr := (hx.mul hx).add (hy.mul hy)
  have h := (hg.differentiable (by simp) (radiusSquared y)).hasDerivAt.comp_hasFDerivAt y hr
  have hm : fderiv ℝ (fun z => z.1 * (g ∘ radiusSquared) z) y (0,1) =
      fderiv ℝ (fun z => z.2 * (g ∘ radiusSquared) z) y (1,0) := by
    rw [(hx.fun_mul h).fderiv, (hy.fun_mul h).fderiv]
    simp
    ring
  fin_cases i <;> fin_cases j
  · rfl
  · exact hm
  · exact hm.symm
  · rfl

theorem radial_weight : ∃ χ : Plane → ℝ, RadialWeight χ := by
  let b : Plane → ℝ := fun y => Real.smoothTransition (1 - radiusSquared y)
  have hb : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub
      ((contDiff_fst.mul contDiff_fst).add (contDiff_snd.mul contDiff_snd)))
  have hp (y : Plane) : 0 ≤ b y := Real.smoothTransition.nonneg _
  have hs : Function.support b ⊆ Metric.closedBall 0 1 := by
    intro y hy
    have hr : 0 < 1 - radiusSquared y := lt_of_not_ge fun h =>
      hy (Real.smoothTransition.zero_of_nonpos h)
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,
      Real.norm_eq_abs,max_le_iff,← sq_le_one_iff_abs_le_one,← sq_le_one_iff_abs_le_one]
    unfold radiusSquared at hr
    constructor <;> nlinarith [sq_nonneg y.1, sq_nonneg y.2]
  have hk : HasCompactSupport b :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  have h₀ : b 0 ≠ 0 :=
    (Real.smoothTransition.pos_of_pos (by simp [radiusSquared])).ne'
  have hmass : 0 < ∫ y, b y :=
    hb.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hk hp h₀
  have hsub : Function.support (fun y => b y / ∫ x, b x) ⊆ Metric.closedBall 0 1 := by
    intro y hy
    exact hs (show b y ≠ 0 from fun h => hy (by simp [h]))
  refine ⟨fun y => b y / ∫ x, b x, hb.div_const _,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsub,
    closure_minimal hsub Metric.isClosed_closedBall, fun y => div_nonneg (hp y) hmass.le, ?_, ?_⟩
  · rw [integral_div, div_self hmass.ne']
  · exact radial_symmetry (fun r => Real.smoothTransition (1 - r) / ∫ x, b x)
      ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).div_const _)

end LocalizedBoundary
