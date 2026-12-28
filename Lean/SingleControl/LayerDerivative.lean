module
public import SingleControl.AwayVelocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Derivatives of the local stream corrector -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

variable {a d : Plane → ℝ} {H J β : ℝ → ℝ}

def phase (d : Plane → ℝ) (p σ : ℝ) (x : Plane) := p - d x * σ⁻¹

def corrector (a d : Plane → ℝ) (H : ℝ → ℝ) (p σ : ℝ) (x : Plane) :=
  (σ*σ * H (phase d p σ x)) * a x

theorem phase_smooth (hd : ContDiff ℝ ∞ d) (p σ : ℝ) :
    ContDiff ℝ ∞ (phase d p σ) := contDiff_const.sub (hd.mul contDiff_const)

theorem corrector_smooth (ha : ContDiff ℝ ∞ a) (hd : ContDiff ℝ ∞ d)
    (hH : ContDiff ℝ ∞ H) (p σ : ℝ) : ContDiff ℝ ∞ (corrector a d H p σ) :=
  (contDiff_const.mul (hH.comp (phase_smooth hd p σ))).mul ha

theorem scaled_deriv (hd : ContDiff ℝ ∞ d) (hH : ∀ r, HasDerivAt H (J r) r)
    (p : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (b : ℝ) (x : Plane) :
    HasFDerivAt (fun z => σ*b * H (phase d p σ z))
      ((-b * J (phase d p σ x)) • fderiv ℝ d x) x := by
  have hx := (hd.differentiable (by simp) x).hasFDerivAt
  have hp := ((hH _).comp_hasFDerivAt x ((hx.mul_const σ⁻¹).const_sub p)).const_mul (σ*b)
  apply hp.congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  simp [phase]
  field_simp

theorem corrector_first (ha : ContDiff ℝ ∞ a) (hd : ContDiff ℝ ∞ d)
    (hH : ∀ r, HasDerivAt H (J r) r) (p : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    fderiv ℝ (corrector a d H p σ) = fun x =>
      (σ*σ * H (phase d p σ x)) • fderiv ℝ a x +
      a x • ((σ*(-1) * J (phase d p σ x)) • fderiv ℝ d x) := by
  funext x
  have h := (scaled_deriv hd hH p hσ σ x).mul ((ha.differentiable (by simp) x).hasFDerivAt)
  simpa only [corrector,sq,mul_neg_one] using! h.fderiv

theorem corrector_second (ha : ContDiff ℝ ∞ a) (hd : ContDiff ℝ ∞ d)
    (hH : ∀ r, HasDerivAt H (J r) r) (hJ : ∀ r, HasDerivAt J (β r) r)
    (p : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x v : Plane) :
    fderiv ℝ (fderiv ℝ (corrector a d H p σ)) x v v =
      a x * β (phase d p σ x) * (fderiv ℝ d x v)^2 -
      σ * J (phase d p σ x) * (2 * fderiv ℝ a x v * fderiv ℝ d x v +
        a x * fderiv ℝ (fderiv ℝ d) x v v) +
      σ^2 * H (phase d p σ x) * fderiv ℝ (fderiv ℝ a) x v v := by
  have h₁ := (scaled_deriv hd hH p hσ σ x).smul
    (((ha.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt)
  have h₂ := ((ha.differentiable (by simp) x).hasFDerivAt).smul
    ((scaled_deriv hd hJ p hσ (-1) x).smul
      (((hd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt))
  rw [corrector_first ha hd hH p hσ]
  have hh := (h₁.add h₂).fderiv
  simp only [Pi.add_def,Pi.smul_apply'] at hh
  rw [hh]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

end SingleControl.Reversal
