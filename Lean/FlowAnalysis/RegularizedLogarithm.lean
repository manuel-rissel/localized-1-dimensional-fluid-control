module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GreenLogarithm

@[expose] public section

/-!
# The actual smooth logarithmic regularization and its Laplacian

The regularization is one half of log(|p|_Euclidean^2 + epsilon^2).
All derivatives below are genuine Frechet derivatives on the existing
product-norm plane.  The explicit coordinate square radius is Euclidean;
it is not identified with the square of the ambient maximum norm.

For positive epsilon the regularization is globally smooth and its actual
coordinate second derivatives give the positive Laplacian kernel. The actual
coordinate-Laplacian identity and its integration-by-parts corollary are
proved in CompactLaplacianIntegration, which adds that differential operator.
No differential equation for the regularization is supplied as a premise.
-/

noncomputable section

namespace FlowAnalysis.RegularizedLogarithm

open GreenLogarithm

abbrev Plane := ℝ × ℝ

def regularizedLog (ε : ℝ) (p : Plane) : ℝ :=
  (1 / 2 : ℝ) * Real.log (squareRadius p + ε ^ 2)

def regularizedKernel (ε : ℝ) (p : Plane) : ℝ :=
  2 * ε ^ 2 / (squareRadius p + ε ^ 2) ^ 2

theorem denominator_pos {ε : ℝ} (hε : 0 < ε) (p : Plane) :
    0 < squareRadius p + ε ^ 2 := by
  dsimp [squareRadius]
  nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_pos_of_pos hε]

theorem denominator_contDiff (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => squareRadius p + ε ^ 2) :=
  ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).add contDiff_const

theorem regularizedLog_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizedLog ε) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact contDiffAt_const.mul
    ((denominator_contDiff ε).contDiffAt.log (denominator_pos hε p).ne')

theorem regularizedKernel_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizedKernel ε) :=
  contDiff_const.div ((denominator_contDiff ε).pow 2)
    (fun p => pow_ne_zero 2 (denominator_pos hε p).ne')

theorem regularizedKernel_nonneg (ε : ℝ) (p : Plane) :
    0 ≤ regularizedKernel ε p := by
  unfold regularizedKernel
  positivity

/-- The actual first Frechet derivative, evaluated on an arbitrary vector. -/
theorem fderiv_regularizedLog {ε : ℝ} (hε : 0 < ε) (p v : Plane) :
    fderiv ℝ (regularizedLog ε) p v = dot p v / (squareRadius p + ε ^ 2) := by
  have hq := (denominator_pos hε p).ne'
  have hd := (((squareRadius_hasFDerivAt p).add_const (ε ^ 2)).log hq).const_mul
    (1 / 2 : ℝ)
  change fderiv ℝ (fun q => (1 / 2 : ℝ) * Real.log (squareRadius q + ε ^ 2)) p v = _
  rw [hd.fderiv]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, dot]
  field_simp

/-- The complete continuous-linear first derivative, not only its
coordinate evaluations. -/
theorem hasFDerivAt_regularizedLog {ε : ℝ} (hε : 0 < ε) (p : Plane) :
    HasFDerivAt (regularizedLog ε)
      ((squareRadius p + ε ^ 2)⁻¹ •
        (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hd := ((regularizedLog_contDiff hε).differentiable (by simp) p).hasFDerivAt
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro v
  rw [fderiv_regularizedLog hε]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    div_eq_mul_inv, dot]
  ring

/-- Differentiating the actual first derivative gives the complete
bilinear second derivative when evaluated on arbitrary directions. -/
theorem fderiv_fderiv_regularizedLog {ε : ℝ} (hε : 0 < ε) (p e v : Plane) :
    fderiv ℝ (fun q => fderiv ℝ (regularizedLog ε) q e) p v =
      dot v e / (squareRadius p + ε ^ 2) -
        2 * dot p e * dot p v / (squareRadius p + ε ^ 2) ^ 2 := by
  have hq := (denominator_pos hε p).ne'
  have heq : (fun q => fderiv ℝ (regularizedLog ε) q e) =
      fun q => dot q e * (squareRadius q + ε ^ 2)⁻¹ := by
    funext q
    simpa only [div_eq_mul_inv] using fderiv_regularizedLog hε q e
  rw [heq]
  have hinv := (hasDerivAt_inv hq).comp_hasFDerivAt p
    ((squareRadius_hasFDerivAt p).add_const (ε ^ 2))
  have hd := (dot_hasFDerivAt p e).mul hinv
  change HasFDerivAt (fun q => dot q e * (squareRadius q + ε ^ 2)⁻¹) _ p at hd
  rw [hd.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    dot, Function.comp_def]
  field_simp
  ring


end FlowAnalysis.RegularizedLogarithm
