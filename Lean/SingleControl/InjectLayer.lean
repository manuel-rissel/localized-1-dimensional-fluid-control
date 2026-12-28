module
public import SingleControl.InjectField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuous scaled values and gradients in the collar -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 360000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {d g ψ : Plane → ℝ} {r : ℝ} {φ : ℝ → ℝ} {V : Plane → Vec}


abbrev Parameter := ℝ × ℝ × Plane

def slope (d g : Plane → ℝ) (φ : ℝ → ℝ) (p : Parameter) :=
  (p.1*φ p.2.1) • gradient g p.2.2 + (g p.2.2 * deriv φ p.2.1) • gradient d p.2.2

theorem slope_continuous (hd : ContDiff ℝ ∞ d) (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ) :
    Continuous (slope d g φ) :=
  ((continuous_fst.mul (hφ.continuous.comp continuous_snd.fst)).smul
    ((continuous_gradient hg).comp continuous_snd.snd)).add
      (((hg.continuous.comp continuous_snd.snd).mul
        ((smooth_deriv hφ).continuous.comp continuous_snd.fst)).smul
         ((continuous_gradient hd).comp continuous_snd.snd))

theorem gradient_slope (hd : ContDiff ℝ ∞ d) (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ)
    (hr : 0 < r) (x : Plane) :
    r • gradient (sectionValue φ r d * g) x = slope d g φ (r,d x/r,x) := by
  rw [gradient_mul (section_smooth hφ hd r) hg,section_grad hφ hd,
    smul_add,smul_smul,smul_smul,smul_smul]
  rw [show r * g x * (deriv φ (d x/r)/r) = g x * deriv φ (d x/r) by field_simp]
  rfl

def rescaled (φ : ℝ → ℝ) (d : Plane → ℝ) (V : Plane → Vec) (p : Parameter) : Vec × ℝ × Vec :=
  (φ p.2.1 • V p.2.2,
    p.1 * (φ p.2.1 * divergence V p.2.2) + deriv φ p.2.1 * coeff d V p.2.2,
    p.1 • slope d (divergence V) φ p + slope d (coeff d V) (deriv φ) p)

theorem rescaled_continuous (hφ : ContDiff ℝ ∞ φ) (hd : ContDiff ℝ ∞ d)
    (hV : ContDiff ℝ ∞ V) : Continuous (rescaled φ d V) := by
  have h₁ := slope_continuous hd (divergence_smooth hV) hφ
  have h₂ := slope_continuous hd (coeff_smooth hd hV) (smooth_deriv hφ)
  have h₃ := (smooth_deriv hφ).continuous
  have h₄ := (divergence_smooth hV).continuous
  have h₅ := (coeff_smooth hd hV).continuous
  have h₆ := hφ.continuous
  have h₇ := hV.continuous
  unfold rescaled
  fun_prop

theorem gradient_add (hd : ContDiff ℝ ∞ d) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    gradient (d+g) x = gradient d x + gradient g x := by
  change gradMap (fderiv ℝ (d+g) x) = gradMap (fderiv ℝ d x) + gradMap (fderiv ℝ g x)
  rw [fderiv_add (hd.differentiable (by simp) x) (hg.differentiable (by simp) x),map_add]

theorem rescaled_values (hφ : ContDiff ℝ ∞ φ) (hd : ContDiff ℝ ∞ d)
    (hV : ContDiff ℝ ∞ V) (hr : 0 < r) (x : Plane) :
    let p := rescaled φ d V (r,d x/r,x)
    field φ r d V x = r • p.1 ∧ profile φ r d V x = p.2.1 ∧
      r • gradient (profile φ r d V) x = p.2.2 := by
  refine ⟨?_,rfl,?_⟩
  · exact (smul_smul r (φ (d x/r)) (V x)).symm
  · have h₁ : ContDiff ℝ ∞ (sectionValue φ r d * divergence V) :=
      (section_smooth hφ hd r).mul (divergence_smooth hV)
    have h₂ : ContDiff ℝ ∞ (sectionValue (deriv φ) r d * coeff d V) :=
      (section_smooth (smooth_deriv hφ) hd r).mul (coeff_smooth hd hV)
    have h₃ : ContDiff ℝ ∞ (r • (sectionValue φ r d * divergence V)) := contDiff_const.smul h₁
    unfold profile
    rw [gradient_add h₃ h₂,gradient_scale h₁,smul_add,
      gradient_slope hd (coeff_smooth hd hV) (smooth_deriv hφ) hr,
      gradient_slope hd (divergence_smooth hV) hφ hr]
    rfl

theorem layer_bounds (dom : Domain Ω Γ) (hφ : ContDiff ℝ ∞ φ)
    (hd : ContDiff ℝ ∞ d) (hV : ContDiff ℝ ∞ V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ x ∈ strip Ω d r,
      ‖field φ r d V x‖ ≤ r*M ∧ ‖profile φ r d V x‖ ≤ M ∧
        ‖gradient (profile φ r d V) x‖ ≤ M/r := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_Icc.prod dom.bounded.isCompact_closure)).exists_bound_of_continuousOn (s := Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ closure Ω)
      (rescaled_continuous hφ hd hV).continuousOn
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro r hr x hx
  have ht : |d x/r| ≤ 1 := by rw [abs_div,abs_of_pos hr.1]; exact (div_le_one hr.1).mpr hx.2
  have he := (hM (r,d x/r,x) ⟨Ioc_subset_Icc_self hr,abs_le.mp ht,subset_closure hx.1⟩).trans
    (le_abs_self M)
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at he
  obtain ⟨hv,hq,hg⟩ := rescaled_values hφ hd hV hr.1 x
  rw [hv,hq,norm_smul,Real.norm_of_nonneg hr.1.le]
  refine ⟨mul_le_mul_of_nonneg_left he.1 hr.1.le,he.2.1,(le_div_iff₀ hr.1).mpr ?_⟩
  rw [mul_comm]
  have hh := congrArg norm hg
  rw [norm_smul,Real.norm_of_nonneg hr.1.le] at hh
  exact hh.le.trans he.2.2

end SingleControl.Injection
