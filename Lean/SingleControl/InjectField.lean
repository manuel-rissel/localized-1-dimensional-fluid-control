module
public import SingleControl.InjectVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A divergence lift with the prescribed boundary value -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 360000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {d g ψ : Plane → ℝ} {r : ℝ} {φ : ℝ → ℝ} {V : Plane → Vec}


theorem div_product (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V) (x : Plane) :
    divergence (g • V) x = g x * divergence V x + ⟪gradient g x,V x⟫_ℝ := by
  have he := (((hg.differentiable (by simp) x).hasFDerivAt).smul
    (hV.differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [divergence,Fin.sum_univ_two,he,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    PiLp.inner_apply,Real.inner_apply,gradient_zero,gradient_one]
  simp [axis]
  ring

def sectionValue (φ : ℝ → ℝ) (r : ℝ) (d : Plane → ℝ) (x : Plane) := φ (d x / r)

theorem section_smooth (hφ : ContDiff ℝ ∞ φ) (hd : ContDiff ℝ ∞ d) (r : ℝ) :
    ContDiff ℝ ∞ (sectionValue φ r d) := hφ.comp (hd.div_const r)

theorem smooth_deriv (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (deriv φ) :=
  ContDiff.deriv' (by simpa)

theorem section_grad (hφ : ContDiff ℝ ∞ φ) (hd : ContDiff ℝ ∞ d) (r : ℝ) (x : Plane) :
    gradient (sectionValue φ r d) x = (deriv φ (d x/r)/r) • gradient d x := by
  apply chain_gradient (g := fun t => φ (t/r)) hd
  have h := ((hφ.differentiable (by simp) (d x/r)).hasDerivAt.comp (d x)
    ((hasDerivAt_id' (d x)).div_const r))
  exact h.congr_deriv (by ring)

theorem gradient_mul (hg : ContDiff ℝ ∞ g) (hd : ContDiff ℝ ∞ d) (x : Plane) :
    gradient (g*d) x = g x • gradient d x + d x • gradient g x := by
  change gradMap (fderiv ℝ (g*d) x) = g x • gradMap (fderiv ℝ d x) +
    d x • gradMap (fderiv ℝ g x)
  rw [fderiv_mul (hg.differentiable (by simp) x) (hd.differentiable (by simp) x),
    map_add,map_smul,map_smul]

theorem gradient_scale (hg : ContDiff ℝ ∞ g) (r : ℝ) (x : Plane) :
    gradient (r • g) x = r • gradient g x := by
  change gradMap (fderiv ℝ (fun y => r*g y) x) = r • gradMap (fderiv ℝ g x)
  rw [fderiv_const_mul (hg.differentiable (by simp) x) r,map_smul]

def coeff (d : Plane → ℝ) (V : Plane → Vec) (x : Plane) := ⟪gradient d x,V x⟫_ℝ

theorem coeff_smooth (hd : ContDiff ℝ ∞ d) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (coeff d V) := (smooth_gradient hd).inner ℝ hV

def field (φ : ℝ → ℝ) (r : ℝ) (d : Plane → ℝ) (V : Plane → Vec) :=
  (r • sectionValue φ r d) • V

def profile (φ : ℝ → ℝ) (r : ℝ) (d : Plane → ℝ) (V : Plane → Vec) :=
  r • (sectionValue φ r d * divergence V) + sectionValue (deriv φ) r d * coeff d V

theorem field_smooth (hφ : ContDiff ℝ ∞ φ) (hd : ContDiff ℝ ∞ d)
    (hV : ContDiff ℝ ∞ V) (r : ℝ) : ContDiff ℝ ∞ (field φ r d V) :=
  (contDiff_const.smul (section_smooth hφ hd r)).smul hV

theorem field_profile (hφ : ContDiff ℝ ∞ φ) (hd : ContDiff ℝ ∞ d)
    (hV : ContDiff ℝ ∞ V) (hr : 0 < r) :
    divergence (field φ r d V) = profile φ r d V := by
  ext x
  unfold field profile
  have hg : ContDiff ℝ ∞ (r • sectionValue φ r d) := contDiff_const.smul (section_smooth hφ hd r)
  rw [div_product hg hV,
    gradient_scale (section_smooth hφ hd r),section_grad hφ hd,smul_smul,
    mul_div_cancel₀ _ hr.ne',real_inner_smul_left]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,sectionValue,coeff,mul_assoc]

theorem profile_boundary (h : Depth Ω d) (h₀ : φ 0 = 0) (h₁ : deriv φ 0 = 1) (ψ : Plane → ℝ)
    (r : ℝ) : EqOn (profile φ r d (ψ • gradient d)) ψ (frontier Ω) := by
  intro x hx
  simp [profile,sectionValue,coeff,h.zero _ hx,h₀,h₁,real_inner_smul_right,
    h.normal _ hx]

end SingleControl.Injection
