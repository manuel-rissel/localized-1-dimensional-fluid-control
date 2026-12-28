module
public import SingleControl.Theorems.IntegratedCurlPower
import Mathlib.Tactic.Positivity

/-! # Retaining dissipation with unequal viscosities -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}

/-- The same estimate handles viscosity errors paired against curls
in the momentum equation and against gradients in the scalar equation. -/
theorem remainder {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hκ : 0 < κ) (hν : κ ≤ ν) (μ : ℝ) (z w : V) :
    2 * (-ν * ⟪z-w,z⟫_ℝ + μ * ⟪z-w,w⟫_ℝ) + κ/2 * ‖z-w‖^2 ≤
    2 * (-κ * ⟪z-w,z⟫_ℝ + κ * ⟪z-w,w⟫_ℝ) + κ * ‖z-w‖^2 +
      (κ/2)⁻¹ * (ν-μ)^2 * ‖w‖^2 := by
  have h : 2 * ⟪z-w,(μ-ν) • w⟫_ℝ ≤ κ/2 * ‖z-w‖^2 + (κ/2)⁻¹ * ‖(μ-ν) • w‖^2 := by
    have h := mul_le_mul_of_nonneg_left (real_inner_le_norm (z-w) ((μ-ν) • w))
      (by norm_num : (0:ℝ) ≤ 2)
    rw [← mul_assoc] at h
    exact h.trans (two_mul_le_add_mul_sq (half_pos hκ))
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sub_sq_comm μ ν] at h
  have he : ⟪z-w,z⟫_ℝ - ⟪z-w,w⟫_ℝ = ‖z-w‖^2 := by
    rw [← inner_sub_right,real_inner_self_eq_norm_sq]
  rw [sub_eq_iff_eq_add.mp he]
  linarith only [h,mul_le_mul_of_nonneg_right hν (sq_nonneg ‖z-w‖)]

theorem velocity_power (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hκ : 0 < κ) (hν : κ ≤ ν) (μ : ℝ) (F G : ℝ → H Ω) (u v : ℝ → X Ω) (t : ℝ) :
    2 * (velocityRHS l ν F u - velocityRHS l μ G v) t (u t - v t) +
        κ/2 * ‖curl Ω (u t-v t)‖^2 ≤
      (‖F t-G t‖^2 + (κ/2)⁻¹ * (ν-μ)^2 * ‖curl Ω (v t)‖^2) +
        (1 + (4*K^2/κ)*‖v t‖^2) * ‖val Ω (u t-v t)‖^2 := by
  have h := dom.forced_difference_power l hκ F G u v t
  simp only [Pi.sub_apply,sub_apply,velocityRHS_apply,map_sub] at h ⊢
  have hr := remainder hκ hν μ (curl Ω (u t)) (curl Ω (v t))
  simp only [inner_sub_left] at hr
  linarith only [h,hr]

theorem curl_power (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hκ : 0 < κ) (hν : κ ≤ ν) (μ : ℝ) (w v : X Ω) (D A f g : H Ω)
    (hw : DirichletGraph (curl Ω w) D) (hv : DirichletGraph (curl Ω v) A) :
    2 * ⟪D-A,curlFlux ν w D f - curlFlux μ v A g⟫_ℝ + κ/2 * ‖D-A‖^2 ≤
    LocalizedBoundary.curlConstant Ω K (κ/2) *
      (‖f-g‖^2 + ‖val Ω (w-v)‖ * ‖w-v‖ * (scalarFour (curl Ω v))^2) +
      (κ/2)⁻¹ * (ν-μ)^2 * ‖A‖^2 := by
  have h := flux_power dom l hκ w v D A f g hw hv
  simp only [curlFlux,inner_sub_right,inner_add_right,real_inner_smul_right] at h ⊢
  linarith only [h,remainder hκ hν μ D A]

end SingleControl.Theorems.IntegratedCurl
