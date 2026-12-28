module

public import Planar.FreeControl.Equation

/-! # The difference inequality for (A.6) -/

@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {ν T Δ s b t d : ℝ} {F G : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μΩ" => volume.restrict Ω
variable {z y : ℝ → Scalar Ω} {W V A B : ℝ → H Ω} {f a : ℝ → ℝ}
  {z₀ y₀ : Scalar Ω} {M R K C : ℝ}
variable {L P : ℝ → Scalar Ω →L[ℝ] H Ω}

/-- Change the data while holding the second solution fixed. -/
def residual (F G : ℝ → H Ω) (L P : ℝ → Scalar Ω →L[ℝ] H Ω)
    (y : ℝ → Scalar Ω) (t : ℝ) := F t - G t + (L t - P t) (y t)

theorem residual_mem (hf : MemLp F 2 τ) (hg : MemLp G 2 τ)
    (hl : ContinuousOn L (Icc 0 T)) (hp : ContinuousOn P (Icc 0 T))
    (hy : ContinuousOn y (Icc 0 T)) : MemLp (residual F G L P y) 2 τ := by
  have h := (hl.sub hp).clm_apply hy
  exact (hf.sub hg).add ((memLp_two_iff_integrable_sq_norm
    (h.aestronglyMeasurable measurableSet_Icc)).mpr ((h.norm.pow 2).integrableOn_compact isCompact_Icc))

def cost (dom : Domain Ω Γ) (K : ℝ) :=
  K * ‖curl Ω‖ * ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2

theorem mixed (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K) (u : Scalar Ω)
    {v : Scalar Ω} {g : H Ω} (hv : DirichletGraph v g) :
    ‖advect (reconstruction dom.curl_bijective u) v‖^2 ≤
      cost dom K * scalarFour v ^ 2 * ‖u‖^2 := by
  let D := (reconstruction dom.curl_bijective).toContinuousLinearMap
  have h : ‖val Ω (D u)‖ * ‖D u‖ ≤ (‖D‖ * ‖u‖)^2 := by
    exact (mul_le_mul_of_nonneg_right (norm_val_le Ω _) (norm_nonneg _)).trans
      (by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm u) 2)
  have hk := l.nonneg
  refine (advect_sq l (D u) hv).trans ?_
  rw [mul_assoc (K * ‖curl Ω‖)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) (sq_nonneg _)).trans_eq ?_
  unfold cost D
  ring

theorem three (a b c : H Ω) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2) := by
  have h := (norm_add_le (a+b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  linarith only [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)]

/-- The first solution advects the difference with zero Dirichlet trace.
The coefficient in front of its energy uses only the *second* vorticity. -/
theorem difference_power (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (hl : ‖L t‖ ≤ M)
    (hu : DirichletGraph (z t) (W t)) (hv : DirichletGraph (y t) (V t)) :
    2 * ⟪W t-V t,reducedFlux dom ν L F z W t - reducedFlux dom ν P G y V t⟫_ℝ +
      ν * ‖W t-V t‖^2 ≤
        (3*ν⁻¹) * ‖residual F G L P y t‖^2 +
        ((3*ν⁻¹)*(M^2 + cost dom K * scalarFour (y t)^2)) * ‖z t-y t‖^2 := by
  let R := reconstruction dom.curl_bijective
  let u := z t - y t
  let J := residual F G L P y t
  let B := L t u + advect (R u) (y t) + J
  have h₁ : ‖L t u‖^2 ≤ M^2 * ‖u‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((L t).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))) 2
  have h₂ : ‖B‖^2 ≤ 3 * (M^2 * ‖u‖^2 + cost dom K * scalarFour (y t)^2 * ‖u‖^2 + ‖J‖^2) :=
    (three _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add h₁ (mixed dom l u hv)) le_rfl) (by norm_num))
  have he : reducedFlux dom ν L F z W t - reducedFlux dom ν P G y V t =
      advect (R (z t)) u + B - ν • (W t-V t) := by
    have h₃ := advect_sub l (R (z t)) (R (y t)) hu hv
    rw [← map_sub] at h₃
    unfold reducedFlux B J residual u R
    simp only [sub_apply,map_sub,smul_sub] at h₃ ⊢
    rw [sub_eq_iff_eq_add.mp h₃]
    abel
  rw [he,inner_sub_right,inner_add_right,dom.advect_cancel _ (hu.sub hv),
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  change 2 * (0 + ⟪W t-V t,B⟫_ℝ - ν * ‖W t-V t‖^2) + ν * ‖W t-V t‖^2 ≤
    (3*ν⁻¹) * ‖J‖^2 + ((3*ν⁻¹)*(M^2 + cost dom K * scalarFour (y t)^2)) * ‖u‖^2
  linarith only [young hν (W t - V t) B,mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hν.le)]

end Planar.FreeControl
