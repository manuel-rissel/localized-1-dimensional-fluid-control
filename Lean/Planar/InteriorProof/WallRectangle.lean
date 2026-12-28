module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.WallPolar

/-!
# Flux on the closed polar rectangle

Only first derivatives of the disc chart are continuous at the wall.
Second derivatives are used on the open strip, where they cancel in
the Piola divergence. The local calculation adapts the global one in
Boundary.Piola (Apache-2.0).
-/

@[expose] public section
noncomputable section
namespace Planar.Interior.Angular
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open LocalizedBoundary.Green
open scoped Topology ContDiff Real

variable {B X : Plane → Plane}

/-- The local Piola calculation also supplies differentiability, as
needed by the rectangular divergence formula. -/
theorem piola_at {z : Plane} (hb : ContDiffAt ℝ ∞ B z) (hx : ContDiff ℝ ∞ X) :
    DifferentiableAt ℝ (piola B X) z ∧
    div (piola B X) z = (fderiv ℝ B z).det * div X (B z) := by
  have h := ((hx.differentiable (by simp) (B z)).hasFDerivAt).comp z
    (hb.differentiableAt (by simp)).hasFDerivAt
  have hd (v : Plane) := ((hb.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have hdπ := ((h.fst.mul (hd (0,1)).snd).sub (h.snd.mul (hd (0,1)).fst)).prodMk
    ((h.snd.mul (hd (1,0)).fst).sub (h.fst.mul (hd (1,0)).snd))
  refine ⟨hdπ.differentiableAt,?_⟩
  have hsym := hb.isSymmSndFDerivAt (by simp) (1,0) (0,1)
  have hdet : (fderiv ℝ B z).det = _ := Transit.det_columns _
  rw [hdet]
  unfold div
  have hei : fderiv ℝ (piola B X) z = _ := hdπ.fderiv
  rw [hei]
  simp [hsym,Transit.area]
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ X (B z)) (fderiv ℝ B z (1,0)),
    FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ X (B z)) (fderiv ℝ B z (0,1))]
  simp
  ring

private theorem piola_continuous (hb : ContDiff ℝ 1 B) (hx : ContDiff ℝ ∞ X) :
    Continuous (piola B X) := by
  have h := hx.continuous.comp hb.continuous
  have hd (v : Plane) := (hb.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  exact ((h.fst.mul (hd (0,1)).snd).sub (h.snd.mul (hd (0,1)).fst)).prodMk
    ((h.snd.mul (hd (1,0)).fst).sub (h.fst.mul (hd (1,0)).snd))

private theorem div_continuous (hx : ContDiff ℝ ∞ X) :
    Continuous (div X) := by
  have hd := hx.continuous_fderiv (by simp)
  exact (hd.clm_apply (continuous_const (y := ((1,0) : Plane)))).fst.add
    (hd.clm_apply (continuous_const (y := ((0,1) : Plane)))).snd

/-- Rectangle formula in the specific form needed for polar coordinates. -/
theorem rectangle {Y : Plane → Plane} {g : Plane → ℝ}
    (hc : Continuous Y) (hg : Continuous g)
    (hd : ∀ z ∈ strip, DifferentiableAt ℝ Y z ∧ div Y z = g z)
    (hzero : ∀ t, (Y (0,t)).1 = 0) (hper : ∀ r, (Y (r,π)).2 = (Y (r,-π)).2) :
    (∫ q in box, g q) = ∫ t in -π..π, (Y (1,t)).1 := by
  have ha : g =ᵐ[volume.restrict box] div Y := by
    rw [← strip_restrict]
    filter_upwards [ae_restrict_mem measurable_strip] with z hz
    exact (hd z hz).2.symm
  have hi : IntegrableOn (div Y) box :=
    (hg.continuousOn.integrableOn_compact (show IsCompact box from isCompact_Icc)).congr_fun_ae ha
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun q => (Y q).1) (fun q => (Y q).2)
    (fun q => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ Y q))
    (fun q => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ Y q))
    (0,-π) (1,π) ⟨zero_le_one,by dsimp; linarith [Real.pi_pos]⟩
    hc.fst.continuousOn hc.snd.continuousOn
    (fun z hz => (hd z hz).1.hasFDerivAt.fst) (fun z hz => (hd z hz).1.hasFDerivAt.snd) hi
  rw [integral_congr_ae ha]
  refine h.trans ?_
  simp only [hzero,hper,sub_self,zero_add,intervalIntegral.integral_zero,sub_zero]

theorem polar_flux (hb : ContDiff ℝ 1 B) (hi : ∀ q ∈ strip, ContDiffAt ℝ ∞ B q)
    (hx : ContDiff ℝ ∞ X) (hzero : ∀ t, B (0,t) = B (0,0))
    (hper : ∀ r, B (r,π) = B (r,-π)) :
    (∫ q in box, (fderiv ℝ B q).det * div X (B q)) =
      ∫ t : WallParameter, Transit.area (X (B (1,t.val)))
        (deriv (fun s => B (1,s)) t.val) ∂angularMeasure := by
  have hc := (ContinuousLinearMap.continuous_det.comp (hb.continuous_fderiv (by simp))).mul
    ((div_continuous hx).comp hb.continuous)
  have h₁ (r t : ℝ) : deriv (fun s => B (r,s)) t = fderiv ℝ B (r,t) (0,1) :=
    ((hb.differentiable (by simp) (r,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))).deriv
  have h₂ (r t : ℝ) : deriv (fun s => B (s,t)) r = fderiv ℝ B (r,t) (1,0) :=
    ((hb.differentiable (by simp) (r,t)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r t))).deriv
  have hz (t : ℝ) : (piola B X (0,t)).1 = 0 := by
    have h : fderiv ℝ B (0,t) (0,1) = 0 := by
      rw [← h₁,funext hzero,deriv_const]
    simp [piola,h]
  have hp (r : ℝ) : (piola B X (r,π)).2 = (piola B X (r,-π)).2 := by
    have h : fderiv ℝ B (r,π) (1,0) = fderiv ℝ B (r,-π) (1,0) := by
      rw [← h₂,← h₂,funext hper]
    simp only [piola,hper,h]
  refine (rectangle (piola_continuous hb hx) hc (fun z h => piola_at (hi z h) hx) hz hp).trans ?_
  let f (t : ℝ) := Transit.area (X (B (1,t))) (deriv (fun s => B (1,s)) t)
  change _ = ∫ t : WallParameter, f t.val ∂Measure.comap Subtype.val volume
  rw [integral_subtype_comap measurableSet_Icc f,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  dsimp only [f,piola,Transit.area]
  rw [h₁]
  ring

end Planar.Interior.Angular
