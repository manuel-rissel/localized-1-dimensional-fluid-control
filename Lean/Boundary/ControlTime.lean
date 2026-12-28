module
public import Boundary.Primitive
public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Time derivatives of the prescribed controls

The compact support of the test removes both endpoint terms. For a
parameter-dependent signal the time derivative is the differential
evaluated on the constant vector in the time direction.
-/
@[expose] public section
namespace LocalizedBoundary
open Set MeasureTheory
open scoped ContDiff

theorem control_time {a b : ℝ} {χ α : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hs : tsupport χ ⊆ Ioo a b) (ha : ContDiff ℝ ∞ α) :
    IntegrableOn (fun t => deriv χ t * α t + χ t * deriv α t) (Ioo a b) ∧
      (∫ t in Ioo a b, deriv χ t * α t + χ t * deriv α t) = 0 := by
  have hd (t : ℝ) : HasDerivAt (χ * α) (deriv χ t * α t + χ t * deriv α t) t :=
    (hχ.differentiable (by simp) t).hasDerivAt.mul (ha.differentiable (by simp) t).hasDerivAt
  have hc := (hχ.mul ha).continuous_deriv (by simp)
  have he : (fun t => deriv χ t * α t + χ t * deriv α t) = deriv (χ * α) :=
    funext fun t => (hd t).deriv.symm
  rw [he]
  refine ⟨(hc.integrable_of_hasCompactSupport (hk.mul_right.deriv)).integrableOn,?_⟩
  rcases le_total a b with hab | hba
  · have h := intervalIntegral.integral_deriv_eq_sub (a := a) (b := b)
      (fun t _ => (hd t).differentiableAt) (hc.intervalIntegrable _ _)
    have h₁ : χ a = 0 := image_eq_zero_of_notMem_tsupport (fun ha => (hs ha).1.false)
    have h₂ : χ b = 0 := image_eq_zero_of_notMem_tsupport (fun hb => (hs hb).2.false)
    rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo] at h
    simp only [h,Pi.mul_apply,h₁,h₂,zero_mul,sub_self]
  · simp [Ioo_eq_empty_of_le hba]

theorem time_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : E × ℝ → ℝ} (h : ContDiff ℝ ∞ β) :
    Continuous (fun p : E × ℝ => deriv (fun t => β (p.1,t)) p.2) := by
  have hd (p : E × ℝ) :
      HasDerivAt (fun t => β (p.1,t)) (fderiv ℝ β p (0,1)) p.2 :=
    (h.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  simp_rw [fun p => (hd p).deriv]
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

end LocalizedBoundary
