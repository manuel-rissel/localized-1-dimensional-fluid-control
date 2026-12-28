module

public import SingleControl.ResetEvolutionDelay
public import Boundary.CausalEnergy
public import Boundary.AdvectiveBound
public import SingleControl.TwoLiftFeedback

/-! # Sharp enstrophy estimate for freely evolving endpoints -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem sharp_power (hν : 0 < ν) (G B : H Ω) :
    2 * ⟪G,B - ν • G⟫_ℝ ≤ (2*ν)⁻¹ * ‖B‖^2 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hv : 0 < 2*ν := by positivity
  apply le_of_mul_le_mul_left _ hv
  rw [← mul_assoc (2*ν) (2*ν)⁻¹, mul_inv_cancel₀ hv.ne', one_mul]
  nlinarith only [mul_le_mul_of_nonneg_left (real_inner_le_norm G B) hν.le,
    sq_nonneg (2*ν * ‖G‖ - ‖B‖)]

theorem chain_bound {z : ℝ → Scalar Ω} {G A : ℝ → H Ω} {b : ℝ → ℝ}
    (hT : 0 ≤ T) (hz : ContinuousOn z (Icc 0 T)) (hA : MemLp A 2 τ)
    (hG : MemLp G 2 τ) (hg : ∀ᵐ t ∂τ, DirichletGraph (z t) (G t))
    (hw : WeakFlux T z A) (hb : Integrable b τ)
    (hpow : ∀ᵐ t ∂τ, 2 * ⟪G t,A t⟫_ℝ ≤ b t) :
    ‖z T‖^2 - ‖z 0‖^2 ≤ ∫ t, b t ∂τ := by
  rw [hw.chain hz hA hG hg (right_mem_Icc.mpr hT),
    intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  have hi : Integrable (fun r => ⟪G r,A r⟫_ℝ) τ :=
    (hG.norm.integrable_mul hA.norm).mono'
      (hG.aestronglyMeasurable.inner hA.aestronglyMeasurable)
      (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
  exact integral_mono_ae (hi.const_mul 2) hb hpow

variable {x : X Ω} {F : ℝ → H Ω}

theorem sharp (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T) (hf : MemLp F 2 τ)
    {a : EnergyVelocity Ω ν T (val Ω x) F} (p : CurlPath a) :
    ‖p.z T‖^2 - ‖curl Ω x‖^2 ≤ (2*ν)⁻¹ * (∫ t, ‖F t‖^2 ∂τ) := by
  rw [p.value 0 (left_mem_Icc.mpr hT) x a.initial.symm, ← integral_const_mul]
  refine chain_bound hT p.continuous p.flux p.dissipation p.gradient p.equation
    ((hf.integrable_norm_pow (by norm_num)).const_mul _) ?_
  filter_upwards [p.agrees,p.gradient] with t ht hg
  rw [ht] at hg
  have hp := sharp_power hν (p.G t) (turnField Ω (F t))
  rw [turnField_norm,inner_sub_right] at hp
  rw [curlFlux,inner_add_right,inner_sub_right,dom.advect_cancel _ hg]
  linarith only [hp]

theorem decay (dom : Domain Ω Γ) (hT : 0 ≤ T)
    {a : EnergyVelocity Ω ν T (val Ω x) (fun _ => 0)} (p : CurlPath a) :
    ‖curl Ω x‖^2 - ‖p.z T‖^2 = 2*ν * (∫ t, ‖p.G t‖^2 ∂τ) := by
  have h := p.equation.chain p.continuous p.flux p.dissipation p.gradient
    (right_mem_Icc.mpr hT)
  have ha : (fun t => ⟪p.G t,curlFlux ν (a.w t) (p.G t) 0⟫_ℝ)
      =ᵐ[τ] (fun t => -ν * ‖p.G t‖^2) := by
    filter_upwards [p.agrees,p.gradient] with t ht hg
    rw [ht] at hg
    rw [curlFlux,map_zero,add_zero,inner_sub_right,dom.advect_cancel _ hg,
      real_inner_smul_right,real_inner_self_eq_norm_sq,zero_sub,neg_mul]
  rw [p.value 0 (left_mem_Icc.mpr hT) x a.initial.symm]
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      integral_congr_ae ha, integral_const_mul] at h
  linarith only [h]

end SingleControl.ForceFloor
