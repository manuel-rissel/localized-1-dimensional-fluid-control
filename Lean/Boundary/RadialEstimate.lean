module
public import Boundary.RadialWeight
public import Boundary.RadialCalculus
public import Boundary.RadialFlux
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# An interior gradient estimate from a radial average

Differentiate the average of a first derivative with respect to the
radius. A single integration by parts in each coordinate replaces the
Hessian by the Laplacian. Thus the oscillation of the average is bounded
by the radius times the local bound on the source.
-/
@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Metric
open scoped ContDiff

variable {χ u : Plane → ℝ}

private theorem planeCoord_bound (j : Fin 2) {y : Plane}
    (hy : y ∈ closedBall (0:Plane) 1) : |planeCoord j y| ≤ 1 := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at hy
  unfold planeCoord
  split
  · exact hy.1
  · exact hy.2

theorem RadialWeight.oscillation (hχ : RadialWeight χ) (hu : ContDiff ℝ ∞ u)
    (x : Plane) (j : Fin 2) {r B : ℝ} (hr : 0 < r)
    (hb : ∀ s ∈ Ioo 0 r, ∀ y ∈ closedBall (0:Plane) 1, |planarLap u (x+s • y)| ≤ B) :
    |radialMean χ u x j r - fderiv ℝ u x (axis j)| ≤ B*r := by
  let a := radialMean χ u x j
  have hc : Continuous a := continuous_iff_continuousAt.mpr fun t =>
    (hχ.deriv hu x j t).continuousAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope a _ hr hc.continuousOn
    (fun t _ => hχ.deriv hu x j t)
  have h0 : a 0 = fderiv ℝ u x (axis j) := by
    simp only [a,radialMean,zero_smul,add_zero,integral_mul_const,hχ.mass,one_mul]
  rw [sub_zero,h0,hχ.flux hu x j hs.1] at he
  rw [← eq_div_iff hr.ne' |>.mp he,abs_mul,abs_of_pos hr]
  apply mul_le_mul_of_nonneg_right _ hr.le
  rw [← Real.norm_eq_abs]
  have hi : Integrable χ := hχ.smooth.continuous.integrable_of_hasCompactSupport hχ.compact
  refine (norm_integral_le_of_norm_le (hi.mul_const B) ?_).trans_eq ?_
  · filter_upwards with y
    by_cases hy : y ∈ tsupport χ
    · rw [norm_mul,Real.norm_eq_abs (χ y),abs_of_nonneg (hχ.nonneg _),Real.norm_eq_abs,abs_mul]
      apply mul_le_mul_of_nonneg_left _ (hχ.nonneg _)
      exact (mul_le_of_le_one_left (abs_nonneg _) (planeCoord_bound _ (hχ.support hy))).trans
        (hb s hs y (hχ.support hy))
    simp [image_eq_zero_of_notMem_tsupport hy]
  rw [integral_mul_const,hχ.mass,one_mul]

theorem interior_gradient :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Plane → ℝ}, ContDiff ℝ ∞ u →
      ∀ (x : Plane) {r K B : ℝ}, 0 < r → 0 ≤ K →
        (∀ y ∈ closedBall (0:Plane) 1, |u (x+r • y)| ≤ K*r) →
        (∀ s ∈ Ioo 0 r, ∀ y ∈ closedBall (0:Plane) 1, |planarLap u (x+s • y)| ≤ B) →
        ‖gradient u x‖ ≤ 2 * (C*K + B*r) := by
  obtain ⟨χ,hχ⟩ := radial_weight
  obtain ⟨C,hC,havg⟩ := hχ.mean_bound
  refine ⟨C,hC,?_⟩
  intro u hu x r K B hr hK hnear hb
  have hj (j : Fin 2) : |fderiv ℝ u x (axis j)| ≤ C*K + B*r := by
    have hh := hχ.oscillation hu x j hr hb
    have he := abs_sub (radialMean χ u x j r) (radialMean χ u x j r - fderiv ℝ u x (axis j))
    rw [sub_sub_cancel] at he
    exact he.trans (add_le_add (havg hu x j hr hK hnear) hh)
  rw [gradient,two_mul]
  apply (norm_add_le _ _).trans
  simpa [norm_smul,axis] using add_le_add (hj 0) (hj 1)

end LocalizedBoundary
