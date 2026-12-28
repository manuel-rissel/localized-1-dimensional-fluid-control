module
public import Boundary.DifferenceEstimate
public import Boundary.DualDifference
public import Boundary.DifferenceControl

/-!
# One stability constant for all subintervals

The time integral in the exponential is increasing. Its value at the
terminal time depends only on the reference velocity and bounds the
kinetic difference throughout the interval. The dissipation at that
same time bounds the integral of the curl difference on any subset.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.EnergyVelocity
open Set Spatial MeasureTheory Filter

variable {Ω : Set Plane} {ν T : ℝ} {x y : H Ω} {F : ℝ → H Ω} {J : Set ℝ}

/-- The reference velocity determines the exponential factor. -/
def stabilityConstant (b : EnergyVelocity Ω ν T y F) (K : ℝ) :=
  Real.exp (∫ r in (0:ℝ)..T, (4*K^2/ν)*‖b.w r‖^2)

theorem stabilityConstant_pos (b : EnergyVelocity Ω ν T y F) (K : ℝ) :
    0 < b.stabilityConstant K := Real.exp_pos _

theorem stabilityConstant_bound (b : EnergyVelocity Ω ν T y F) (K : ℝ)
    (hν : 0 < ν) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.exp (∫ r in (0:ℝ)..t, (4*K^2/ν)*‖b.w r‖^2) ≤ b.stabilityConstant K := by
  have hi : IntegrableOn (fun r => (4*K^2/ν)*‖b.w r‖^2) (Icc (0:ℝ) T) :=
    (b.energy.integrable_norm_pow (by norm_num)).const_mul _
  unfold stabilityConstant
  rw [Real.exp_le_exp,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le (ht.1.trans ht.2)]
  exact integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2))
    (Eventually.of_forall (fun _ => by positivity)) (hi.mono_set Ioc_subset_Icc_self)

/-- Restrict the terminal dissipation estimate to an arbitrary time set. -/
theorem dissipation_on {G : ℝ → H Ω} (a : EnergyVelocity Ω ν T x F) (b : EnergyVelocity Ω ν T y G)
    {C e : ℝ} (hT : 0 ≤ T) (hν : 0 < ν) (hJ : J ⊆ Icc 0 T)
    (hp : ‖(a.U - b.U) T‖^2 + ν * (∫ r in (0:ℝ)..T, ‖curl Ω (a.w r - b.w r)‖^2) ≤ C * e) :
    (∫ t in J, ‖curl Ω ((a.w - b.w) t)‖^2) ≤ (C/ν) * e := by
  let g (r : ℝ) := ‖curl Ω (a.w r - b.w r)‖^2
  have hi : IntegrableOn g (Icc 0 T) :=
    ((curl Ω).comp_memLp' (a.energy.sub b.energy)).integrable_norm_pow (by norm_num)
  have hle : (∫ r in J, g r) ≤ ∫ r in Icc (0:ℝ) T, g r :=
    integral_mono_measure (Measure.restrict_mono_set _ hJ)
      (Eventually.of_forall (fun _ => sq_nonneg _)) hi
  have hfull := (le_add_of_nonneg_left (sq_nonneg _)).trans hp
  rw [intervalIntegral.integral_of_le hT,← integral_Icc_eq_integral_Ioc] at hfull
  refine hle.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hν,mul_comm]
  exact hfull

variable (a : EnergyVelocity Ω ν T x F) (b : EnergyVelocity Ω ν T y F)
  (K : ℝ) (hT : 0 ≤ T) (hν : 0 < ν) (hJ : J ⊆ Icc 0 T)
  (hp : ∀ t ∈ Icc 0 T, ‖(a.U - b.U) t‖^2 +
    ν * (∫ r in (0:ℝ)..t, ‖curl Ω (a.w r - b.w r)‖^2) ≤
      Real.exp (∫ r in (0:ℝ)..t, (4*K^2/ν)*‖b.w r‖^2) * ‖x-y‖^2)

include hT hν hJ hp

/-- Kinetic and integrated vorticity bounds with the same exponential. -/
theorem stability_on :
    (∀ᵐ t ∂volume.restrict J, ‖val Ω ((a.w - b.w) t)‖^2 ≤ b.stabilityConstant K * ‖x-y‖^2) ∧
    (∫ t in J, ‖curl Ω ((a.w - b.w) t)‖^2) ≤ (b.stabilityConstant K/ν) * ‖x-y‖^2 := by
  refine ⟨?_,a.dissipation_on b hT hν hJ (hp T ⟨hT,le_rfl⟩)⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ (ae_restrict_mem measurableSet_Icc),
    ae_restrict_of_ae_restrict_of_subset hJ (a.difference_agrees b)] with t ht he
  rw [← he]
  have hpos : 0 ≤ ∫ r in (0:ℝ)..t, ‖curl Ω (a.w r - b.w r)‖^2 :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
  exact (le_add_of_nonneg_right (mul_nonneg hν.le hpos)).trans ((hp t ht).trans
    (mul_le_mul_of_nonneg_right (b.stabilityConstant_bound K hν ht) (sq_nonneg _)))

/-- The bound for the mixed term is independent of the perturbed path. -/
theorem free_difference (hc : Function.Bijective (curl Ω))
    {Z : ℝ → ℝ} (hZ : MemLp Z 2 (volume.restrict J)) :
    Free.Difference J
      (max (b.stabilityConstant K) (∫ t in J, (Z t)^2) +
        ‖(reconstruction hc).toContinuousLinearMap‖^2 * (b.stabilityConstant K/ν))
      (‖x-y‖^2) (a.w - b.w) Z := by
  obtain ⟨hv,hd⟩ := a.stability_on b K hT hν hJ hp
  have hb := (b.stabilityConstant_pos K).le
  apply Free.difference_of_bounds hc (hb.trans (le_max_left _ _)) (sq_nonneg _) _
    ((a.energy.sub b.energy).mono_measure (Measure.restrict_mono_set _ hJ)) hd
    (div_nonneg hb hν.le) hZ (le_max_right _ _)
  exact hv.mono fun _ ht => ht.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end LocalizedBoundary.EnergyVelocity
