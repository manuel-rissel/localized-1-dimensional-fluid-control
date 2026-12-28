module
public import Boundary.LayerDefs
public import Boundary.ClassicalPoisson
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Differentiating and estimating a radial average

The averaging variable stays in a fixed compact set, so the Hessian
gives a local integrable bound for differentiation in the radius.
For the size estimate, moving one derivative onto the kernel cancels
the radius in the assumed bound for the function.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.RadialWeight
open Set Spatial MeasureTheory Filter Metric
open scoped Topology ContDiff

variable {χ : Plane → ℝ}

theorem deriv {u : Plane → ℝ} (hχ : RadialWeight χ) (hu : ContDiff ℝ ∞ u)
    (x : Plane) (j : Fin 2) (r : ℝ) :
    HasDerivAt (radialMean χ u x j)
      (∫ y, χ y * fderiv ℝ (fderiv ℝ u) (x + r • y) y (axis j)) r := by
  let F (s : ℝ) (y : Plane) := χ y * fderiv ℝ u (x + s • y) (axis j)
  let W (s : ℝ) (y : Plane) := fderiv ℝ (fderiv ℝ u) (x + s • y) y (axis j)
  have hdu := hu.fderiv_right (m := ∞) (by simp)
  have hF (s : ℝ) : Continuous (F s) :=
    hχ.smooth.continuous.mul ((hdu.continuous.comp
      (continuous_const.add ((continuous_const (y := s)).smul continuous_id))).clm_apply continuous_const)
  have hW : Continuous W.uncurry :=
    (((hdu.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply
      continuous_snd).clm_apply continuous_const
  have hd (y : Plane) (s : ℝ) : HasDerivAt (fun t => F t y) (χ y * W s y) s := by
    have hline : HasDerivAt (fun t : ℝ => x + t • y) y s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const y).const_add x
    have h := (hdu.differentiable (by simp) (x + s • y)).hasFDerivAt.comp_hasDerivAt s hline
    simpa only [Function.comp_apply,map_zero,add_zero,F,W] using
      (h.clm_apply (hasDerivAt_const s (axis j))).const_mul (χ y)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall r 1).prod hχ.compact.isCompact
    ).exists_bound_of_continuousOn hW.continuousOn
  have hi : Integrable χ := hχ.smooth.continuous.integrable_of_hasCompactSupport hχ.compact
  have hr : Continuous (fun y => χ y * W r y) :=
    hχ.smooth.continuous.mul (hW.comp (continuous_const.prodMk continuous_id))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun s y => χ y * W s y) (closedBall_mem_nhds r one_pos)
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF r).integrable_of_hasCompactSupport
      (hχ.compact.mul_right (f' := fun y => fderiv ℝ u (x + r • y) (axis j))))
    hr.aestronglyMeasurable ?_ (hi.norm.mul_const C)
    (Eventually.of_forall fun y s _ => hd y s)).2
  filter_upwards with y s hs
  rw [norm_mul]
  by_cases hy : y ∈ tsupport χ
  · exact mul_le_mul_of_nonneg_left (hC (s,y) ⟨hs,hy⟩) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- Integration by parts after rescaling the spatial variable. -/
private theorem mean_ibp {u : Plane → ℝ} (hχ : RadialWeight χ)
    (hu : ContDiff ℝ ∞ u) (x : Plane) (j : Fin 2) (r : ℝ) :
    r * radialMean χ u x j r = -(∫ y, fderiv ℝ χ y (axis j) * u (x + r • y)) := by
  let v (y : Plane) := u (x + r • y)
  have hv : ContDiff ℝ ∞ v := hu.comp
    (contDiff_const.add ((contDiff_const (c := r)).smul contDiff_id))
  have hd (y : Plane) : fderiv ℝ v y (axis j) = r * fderiv ℝ u (x + r • y) (axis j) := by
    have hline : HasFDerivAt (fun z : Plane => x + r • z)
        (r • ContinuousLinearMap.id ℝ Plane) y :=
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).const_add x
    have he : fderiv ℝ v y = (fderiv ℝ u (x + r • y)).comp (r • ContinuousLinearMap.id ℝ Plane) :=
      ((hu.differentiable (by simp) (x + r • y)).hasFDerivAt.comp y hline).fderiv
    rw [he,ContinuousLinearMap.comp_apply,smul_apply,
      ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
  have h := interior_ibp hχ.smooth hχ.compact (subset_univ _) hv (axis j)
  rw [setIntegral_univ,setIntegral_univ] at h
  rw [radialMean,← integral_const_mul]
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans h
  rw [hd,mul_left_comm]

theorem mean_bound (hχ : RadialWeight χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Plane → ℝ}, ContDiff ℝ ∞ u →
      ∀ (x : Plane) (j : Fin 2) {r K : ℝ}, 0 < r → 0 ≤ K →
        (∀ y ∈ closedBall (0:Plane) 1, |u (x + r • y)| ≤ K*r) →
          |radialMean χ u x j r| ≤ C*K := by
  let B (j : Fin 2) := ∫ y, ‖fderiv ℝ χ y (axis j)‖
  have hb (j : Fin 2) : 0 ≤ B j := integral_nonneg fun _ => norm_nonneg _
  refine ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => hb i),?_⟩
  intro u hu x j r K hr hK h
  have hi : Integrable (fun y => fderiv ℝ χ y (axis j)) :=
    ((hχ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
      ).integrable_of_hasCompactSupport (hχ.compact.fderiv_apply ℝ (axis j))
  have hj : B j ≤ ∑ i, B i := Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj hK)
  apply le_of_mul_le_mul_left _ hr
  rw [← abs_of_pos hr,← abs_mul,abs_of_pos hr,hχ.mean_ibp hu,abs_neg,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.norm.mul_const (K*r)) ?_).trans_eq ?_
  · filter_upwards with y
    rw [norm_mul,Real.norm_eq_abs (u _)]
    by_cases hy : y ∈ tsupport χ
    · exact mul_le_mul_of_nonneg_left (h y (hχ.support hy)) (norm_nonneg _)
    · simp [fderiv_of_notMem_tsupport ℝ hy]
  · rw [integral_mul_const]
    unfold B
    ring

end LocalizedBoundary.RadialWeight
