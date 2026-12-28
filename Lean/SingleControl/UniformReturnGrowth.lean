module
public import Boundary.ForcedDifference

/-!
A kinetic estimate on intervals of length comparable to h.
Young's inequality costs h times the squared forcing error. This is
essential for a ball of forces, which can concentrate near an endpoint.
-/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- A one-sided bound absorbs the convection of the error into viscosity. -/
def Growth (l : VelocityInterpolation Ω K) (ν C : ℝ) (v : X Ω) : Prop :=
  ∀ w : X Ω, 2 * convectionForm l w w v ≤
    2 * ν * ‖curl Ω w‖^2 + C * ‖val Ω w‖^2

theorem growth_h1 (l : VelocityInterpolation Ω K) (hν : 0 < ν) (v : X Ω) :
    Growth l ν (4 * K^2 / ν * ‖v‖^2) v := by
  intro w
  refine (mul_le_mul_of_nonneg_left (l.convection_power w v) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  linarith only [sq_nonneg (ν * ‖curl Ω w‖ - 2 * K * ‖v‖ * ‖val Ω w‖),
    sq_nonneg (ν * ‖curl Ω w‖)]

private theorem weighted_work {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hh : 0 < h) (x y : E) :
    2 * ⟪x,y⟫_ℝ ≤ h * ‖y‖^2 + h⁻¹ * ‖x‖^2 := by
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm x y))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  linarith only [sq_nonneg (‖x‖ - h * ‖y‖)]

private theorem growth_power (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hh : 0 < h) (F G : ℝ → H Ω) (u v : ℝ → X Ω) (t : ℝ)
    (hg : Growth l ν C (v t)) :
    2 * (velocityRHS l ν F u - velocityRHS l ν G v) t (u t - v t) ≤
      h * ‖F t - G t‖^2 + (h⁻¹ + C) * ‖val Ω (u t - v t)‖^2 := by
  have hd : ⟪curl Ω (u t - v t),curl Ω (u t)⟫_ℝ -
      ⟪curl Ω (u t - v t),curl Ω (v t)⟫_ℝ = ‖curl Ω (u t - v t)‖^2 := by
    rw [← inner_sub_right,← (curl Ω).map_sub,real_inner_self_eq_norm_sq]
  have hw := weighted_work hh (val Ω (u t - v t)) (F t - G t)
  rw [inner_sub_right] at hw
  have hc := hg (u t - v t)
  rw [← dom.transport_difference l] at hc
  rw [Pi.sub_apply,sub_apply,velocityRHS_apply,velocityRHS_apply]
  linear_combination hw + hc - 2 * ν * hd

variable {x y : H Ω} {F G : ℝ → H Ω}

/-- Uniform kinetic tracking with an independent positive time scale h. -/
theorem track (a : EnergyVelocity Ω ν T x F) (b : EnergyVelocity Ω ν T y G)
    (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hh : 0 < h) (hC : 0 ≤ C)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ)
    (hv : ∀ r ∈ Icc 0 T, Growth l ν C (b.w r)) (hT : 0 ≤ T) :
    ‖a.U T - b.U T‖^2 ≤ Real.exp (T * (h⁻¹ + C)) *
      (‖x-y‖^2 + h * ∫ r in (0:ℝ)..T, ‖F r - G r‖^2) := by
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) : (a.U - b.U) s ∈ Solenoidal Ω :=
    (Solenoidal Ω).sub_mem (a.tangent s hs) (b.tangent s hs)
  have hx := (Solenoidal Ω).sub_mem (a.datum hT) (b.datum hT)
  have hd := EnergyVelocity.dual_sub (E := X Ω) (a.dual l hf) (b.dual l hg)
  have hw := a.energy.sub b.energy
  let D := velocityRHS l ν F a.w - velocityRHS l ν G b.w
  have he := dom.trajectory_power m (x-y) hx (a.w-b.w) D hd hw (a.U-b.U) hz
    (a.difference_agrees b) (a.difference_mode_forces b dom m l hf hg)
  have hfi : IntegrableOn (fun r => ‖F r - G r‖^2) (Icc 0 T) :=
    (hf.sub hg).integrable_norm_pow (by norm_num)
  have hk := forced_comparison (q := fun s => ‖(a.U - b.U) s‖^2) (ν := 0) (d := fun _ => 0) (A := fun _ => h⁻¹ + C)
    (c := ‖x-y‖^2) (p := fun r => D r (a.w r - b.w r)) (f := fun r => h * ‖F r - G r‖^2)
    ((a.continuous.sub b.continuous).norm.pow 2) (integrable_const _) (fun _ => by positivity)
    (power_integrable hd hw) (integrable_const _) (hfi.const_mul h) (fun _ => by positivity)
    (fun s hs => by simpa only [zero_mul, add_zero, Pi.sub_apply] using he s hs)
    (by
      filter_upwards [a.difference_agrees b, ae_restrict_mem measurableSet_Icc] with r hr hrt
      simp only [zero_mul, add_zero, hr]
      exact growth_power dom l hh F G a.w b.w r (hv r hrt))
    T (right_mem_Icc.mpr hT)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, Pi.sub_apply] using hk

end SingleControl.UniformReturn
