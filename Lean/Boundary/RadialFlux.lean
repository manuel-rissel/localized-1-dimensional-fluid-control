module
public import Boundary.LayerDefs
public import Boundary.ClassicalPoisson
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# A radial average of the Hessian

Integration by parts transfers the derivative to the weighted coordinate.
Radial symmetry exchanges the two coordinate indices there. After the
second integration by parts the two diagonal entries of the Hessian
combine into the Laplacian.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory
open scoped ContDiff

variable {χ u : Plane → ℝ}

private theorem coord_smooth (i : Fin 2) : ContDiff ℝ ∞ (planeCoord i) := by
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd

/-- The indices of the coordinate and the derivative can be exchanged
under the integral. The dilation contributes the same factor on both sides. -/
private theorem radial_exchange (hχ : RadialWeight χ) (hu : ContDiff ℝ ∞ u)
    (x : Plane) {r : ℝ} (hr : 0 < r) (i j : Fin 2) :
    (∫ y, (planeCoord i y * χ y) * fderiv ℝ u (x + r • y) (axis j)) =
      ∫ y, (planeCoord j y * χ y) * fderiv ℝ u (x + r • y) (axis i) := by
  let F := fun y : Plane => x + r • y
  have hc : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hd (y v : Plane) : fderiv ℝ (u ∘ F) y v = r * fderiv ℝ u (F y) v := by
    have hf : HasFDerivAt F (r • ContinuousLinearMap.id ℝ Plane) y :=
      ((hasFDerivAt_id y).const_smul r).const_add x
    rw [(((hu.differentiable (by simp) _).hasFDerivAt).comp y hf).fderiv]
    simp
  have hi (a b : Fin 2) :
      r * (∫ y, (planeCoord a y * χ y) * fderiv ℝ u (x + r • y) (axis b)) =
        -(∫ y, fderiv ℝ (fun z => planeCoord a z * χ z) y (axis b) * u (F y)) := by
    have hk : HasCompactSupport (fun z => planeCoord a z * χ z) := hχ.compact.mul_left
    have he := interior_ibp ((coord_smooth a).mul hχ.smooth) hk (subset_univ _)
      (hu.comp hc) (axis b)
    rw [setIntegral_univ, setIntegral_univ] at he
    rw [← integral_const_mul]
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards with y
    rw [hd, mul_left_comm]
  apply mul_left_cancel₀ hr.ne'
  rw [hi, hi]
  simp only [hχ.symm i j]

/-- The radial derivative of the averaged gradient is determined by
the first moments of the Laplacian. -/
theorem RadialWeight.flux (hχ : RadialWeight χ) (hu : ContDiff ℝ ∞ u)
    (x : Plane) (j : Fin 2) {r : ℝ} (hr : 0 < r) :
    (∫ y, χ y * fderiv ℝ (fderiv ℝ u) (x + r • y) y (axis j)) =
      ∫ y, χ y * (planeCoord j y * planarLap u (x + r • y)) := by
  let D (i : Fin 2) (y : Plane) := fderiv ℝ u y (axis i)
  let H (y : Plane) := fderiv ℝ (fderiv ℝ u) (x + r • y)
  let T (a b c : Fin 2) (y : Plane) := (planeCoord a y * χ y) * H y (axis b) (axis c)
  have hd := hu.fderiv_right (m := ∞) (by simp)
  have hD (i : Fin 2) : ContDiff ℝ ∞ (D i) := hd.clm_apply contDiff_const
  have hH : Continuous H :=
    (hd.continuous_fderiv (by simp)).comp (show Continuous (fun y : Plane => x + r • y) by fun_prop)
  have hint (a b c : Fin 2) : Integrable (T a b c) := by
    have hk : HasCompactSupport (fun y => planeCoord a y * χ y) := hχ.compact.mul_left
    exact (((coord_smooth a).continuous.mul hχ.smooth.continuous).mul
      ((hH.clm_apply continuous_const).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hk.mul_right
  have hess (i k : Fin 2) (y : Plane) :
      fderiv ℝ (D i) (x + r • y) (axis k) = H y (axis i) (axis k) := by
    have hs := (hu.contDiffAt (x := x + r • y)).isSymmSndFDerivAt (by simp) (axis k) (axis i)
    unfold D H
    rw [fderiv_clm_apply (hd.differentiable (by simp) _) (differentiableAt_const _)]
    simpa using hs
  have hswap (i : Fin 2) : (∫ y, T i i j y) = ∫ y, T j i i y := by
    simpa only [T, hess] using radial_exchange hχ (hD i) x hr i j
  calc
    _ = ∫ y, T 0 0 j y + T 1 1 j y := by
      apply integral_congr_ae
      filter_upwards with y
      have hy : H y y = y.1 • H y (axis 0) + y.2 • H y (axis 1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        ext <;> simp [axis]
      change χ y * H y y (axis j) = _
      rw [hy]
      simp [T, planeCoord]
      ring
    _ = ∫ y, T j 0 0 y + T j 1 1 y := by
      rw [integral_add (hint _ _ _) (hint _ _ _), integral_add (hint _ _ _) (hint _ _ _),
        hswap 0, hswap 1]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp [T, H, planarLap, axis]
      ring

end LocalizedBoundary
