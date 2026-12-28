module
public import SingleControl.InjectTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A normalized test and its collar Laplacian -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {f u χ : Plane → ℝ} {V : Plane → Vec} {Dg : H Ω} {a : ℝ → ℝ} {σ L C : ℝ}


variable {φ : ℝ → ℝ}

/-- The boundary pairing of the prescribed shape against the outward
unit normal. The function f is normalized on the wall. -/
def flux (Ω : Set Plane) (ψ f : Plane → ℝ) := wallIntegral Ω ψ (gradient f)

def test (φ : ℝ → ℝ) (r : ℝ) (f : Plane → ℝ) := r • sectionValue φ r f

theorem test_grad (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) (hr : 0 < r) :
    gradient (test φ r f) = sectionValue (deriv φ) r f • gradient f := by
  ext1 x
  rw [test,gradient_scale (section_smooth hφ hf r),section_grad hφ hf,
    smul_smul,mul_div_cancel₀ _ hr.ne']
  rfl

theorem test_wall (dom : Domain Ω Γ) (hf : Depth Ω f)
    (hφ : ContDiff ℝ ∞ φ) (h₁ : deriv φ 0 = 1) (hψ : ContDiff ℝ ∞ ψ) (hr : 0 < r) :
    wallIntegral Ω ψ (gradient (test φ r f)) = flux Ω ψ f := by
  have hq := section_smooth (smooth_deriv hφ) hf.smooth r
  rw [test_grad hφ hf.smooth hr,wall_product Ω hψ hq (smooth_gradient hf.smooth)]
  have he (x : Plane) (hx : x ∈ frontier Ω) :
      (ψ * sectionValue (deriv φ) r f) x = 1*ψ x := by
    simp [sectionValue,hf.zero x hx,h₁]
  have hu : ContDiff ℝ ∞ (ψ * sectionValue (deriv φ) r f) := hψ.mul hq
  simpa only [one_mul,flux] using wall_trace dom hu hψ
    (smooth_gradient hf.smooth) (compact_gradient hf.compact) he

theorem test_laplace (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) (hr : 0 < r) :
    r • divergence (gradient (test φ r f)) = profile (deriv φ) r f (gradient f) := by
  let V := gradient (test φ r f)
  have hv : ContDiff ℝ ∞ V :=
    smooth_gradient (show ContDiff ℝ ∞ (test φ r f) from
      contDiff_const.smul (section_smooth hφ hf r))
  have he : field (deriv φ) r f (gradient f) = (fun _ : Plane => r) • V := by
    unfold field V
    rw [test_grad hφ hf hr]
    ext1 x
    exact (smul_smul r (deriv φ (f x/r)) (gradient f x)).symm
  rw [← field_profile (smooth_deriv hφ) hf (smooth_gradient hf) hr,he]
  ext1 x
  rw [div_product contDiff_const hv]
  simp [Spatial.gradient,V]

theorem off_deriv (h : ∀ t : ℝ, 1 < |t| → φ t = 0) (t : ℝ) (ht : 1 < |t|) :
    deriv φ t = 0 := by
  have he : φ =ᶠ[𝓝 t] 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with x hx
    exact h x hx
  simp [he.deriv_eq]

theorem laplace_bound (dom : Domain Ω Γ) (hf : Depth Ω f)
    (hφ : ContDiff ℝ ∞ φ) (hk : ∀ t : ℝ, 1 < |t| → φ t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y : Scalar Ω,
      ⇑y =ᵐ[volume.restrict Ω] divergence (gradient (test φ r f)) → ‖y‖^2 ≤ C/r := by
  obtain ⟨M,_,hm⟩ := layer_bounds dom (smooth_deriv hφ) hf.smooth (smooth_gradient hf.smooth)
  obtain ⟨B,hB,hb⟩ := hf.volume_bound dom
  refine ⟨B*M^2,by positivity,?_⟩
  filter_upwards [hb,Ioo_mem_nhdsGT zero_lt_one] with r hr hr'
  intro y hy
  have he : ⇑(r • y) =ᵐ[volume.restrict Ω] profile (deriv φ) r f (gradient f) := by
    rw [← test_laplace hφ hf.smooth hr'.1]
    filter_upwards [Lp.coeFn_smul r y,hy] with x hx h
    rw [hx,Pi.smul_apply,Pi.smul_apply,h]
  have ht := layer_norm _ he hf dom
    (fun _ _ hx => (outside (smooth_deriv hφ) (off_deriv hk) hf.smooth
      (smooth_gradient hf.smooth) hr'.1 hx).2.1)
    (fun x hx => (hm r (Ioo_subset_Ioc_self hr') x hx).2.1)
  rw [norm_smul,Real.norm_of_nonneg hr'.1.le,mul_pow] at ht
  have h := ht.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  apply (le_div_iff₀ hr'.1).mpr
  exact le_of_mul_le_mul_left (by nlinarith only [h]) hr'.1

end SingleControl.Injection
