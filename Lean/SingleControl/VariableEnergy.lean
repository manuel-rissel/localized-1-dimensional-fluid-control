module
public import Planar.FreeControl.Family
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # A difference estimate with variable viscosity -/
@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {κ μ ν T t : ℝ} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {z y : ℝ → Scalar Ω} {W V : ℝ → H Ω} {z₀ y₀ : Scalar Ω} {M K : ℝ}
  {L P : ℝ → Scalar Ω →L[ℝ] H Ω}

/-- The change of viscosity is transferred to the gradient of the fixed
reference solution. The remaining term has a favorable sign. -/
theorem flux_viscosity (dom : Domain Ω Γ) (κ μ ν : ℝ) (L P : ℝ → Scalar Ω →L[ℝ] H Ω)
    (F G : ℝ → H Ω) (z y : ℝ → Scalar Ω) (W V : ℝ → H Ω) (t : ℝ) :
    reducedFlux dom μ L F z W t - reducedFlux dom ν P G y V t =
      (reducedFlux dom κ L (F + (ν-μ) • V) z W t - reducedFlux dom κ P G y V t)
        - (μ-κ) • (W t-V t) := by
  simp only [reducedFlux,Pi.add_apply,Pi.smul_apply]
  module

theorem viscosity_power (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hk : 0 < κ) (hm : κ ≤ μ) (hl : ‖L t‖ ≤ M)
    (hu : DirichletGraph (z t) (W t)) (hv : DirichletGraph (y t) (V t)) :
    2 * ⟪W t-V t,reducedFlux dom μ L F z W t - reducedFlux dom ν P G y V t⟫_ℝ +
      κ * ‖W t-V t‖^2 ≤
        (3*κ⁻¹) * ‖residual (F + (ν-μ) • V) G L P y t‖^2 +
        ((3*κ⁻¹)*(M^2 + cost dom K * scalarFour (y t)^2)) * ‖z t-y t‖^2 := by
  refine le_trans ?_ (difference_power dom l hk hl hu hv)
  rw [flux_viscosity dom κ,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg _))) zero_le_two) _

theorem Reduced.estimate_viscosity (q : Reduced dom ν T P G y₀ y V)
    (hκ : 0 < κ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {μ : ℝ} {L : ℝ → Scalar Ω →L[ℝ] H Ω} {F : ℝ → H Ω} {z₀ : Scalar Ω}
        {z : ℝ → Scalar Ω} {W : ℝ → H Ω},
      Reduced dom μ T L F z₀ z W → κ ≤ μ →
      (∀ t ∈ Icc 0 T, ‖L t‖ ≤ M) → MemLp (residual (F + (ν-μ) • V) G L P y) 2 τ →
      ∀ t ∈ Icc 0 T, ‖z t-y t‖^2 + κ * (∫ r in Icc 0 t, ‖W r-V r‖^2) ≤
        C * (‖z₀-y₀‖^2 + (3*κ⁻¹) * ∫ r in Icc 0 T, ‖residual (F + (ν-μ) • V) G L P y r‖^2) := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  let a (r : ℝ) := (3*κ⁻¹)*(M^2 + cost dom K * scalarFour (y r)^2)
  have ha : IntegrableOn a (Icc 0 T) :=
    ((integrable_const (M^2)).add ((q.path.four.integrable (by norm_num)).const_mul
      (cost dom K))).const_mul _
  have h₁ : ∀ r, 0 ≤ a r := by
    have hk := l.nonneg
    intro r
    unfold a cost
    positivity
  refine ⟨_,Real.exp_pos (∫ r in (0:ℝ)..T, a r),?_⟩
  intro μ L F z₀ z W p hm hL hR t ht
  let f (r : ℝ) := (3*κ⁻¹)*‖residual (F + (ν-μ) • V) G L P y r‖^2
  have hf : IntegrableOn f (Icc 0 T) := (hR.integrable_norm_pow (by norm_num)).const_mul _
  have h₂ : ∀ r, 0 ≤ f r := fun r => by unfold f; positivity
  have h := (p.path.sub q.path).estimate hκ ha h₁ hf h₂ (by
    filter_upwards [p.path.gradient,q.path.gradient,ae_restrict_mem measurableSet_Icc]
      with r hr hq ht'
    exact viscosity_power dom l hκ hm (hL r ht') hr hq) ht
  simp only [Pi.sub_apply,p.initial,q.initial,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le (ht.1.trans ht.2),← integral_Icc_eq_integral_Ioc,
    f,integral_const_mul] at h
  rw [intervalIntegral.integral_of_le (ht.1.trans ht.2),← integral_Icc_eq_integral_Ioc]
  exact h

end Planar.FreeControl

