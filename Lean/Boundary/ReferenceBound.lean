module
public import Boundary.WorkIdentity
public import Boundary.DifferenceControl

/-!
# A uniform bound on the reference exponential

The unforced work identity controls the total dissipation by the initial
kinetic energy. Reconstruction then bounds the integrated squared H¹ norm.
Only the constant term in the exponent requires an upper bound on the
length of the free interval.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory

variable {Ω Γ : Set Plane} {ν d : ℝ} {x : H Ω}

def referenceBound (h : Domain Ω Γ) (ν T : ℝ) (x : H Ω) (K : ℝ) : ℝ :=
  Real.exp (T + (4 * K^2 / ν) * ‖(reconstruction h.curl_bijective).toContinuousLinearMap‖^2 *
    (‖x‖^2 / (2 * ν)))

theorem referenceBound_pos (h : Domain Ω Γ) (ν T : ℝ) (x : H Ω) (K : ℝ) :
    0 < referenceBound h ν T x K := Real.exp_pos _

theorem EnergyVelocity.unforced_bound (b : EnergyVelocity Ω ν d x (fun _ => 0))
    (h : Domain Ω Γ) (hν : 0 < ν) (K : ℝ) {T : ℝ} (_hd : 0 ≤ d) (hdT : d ≤ T)
    (t : ℝ) (ht : t ∈ Icc 0 d) :
    Real.exp (∫ r in (0:ℝ)..t, 1 + (4 * K^2 / ν) * ‖b.w r‖^2) ≤
      referenceBound h ν T x K := by
  have hw := b.work h (memLp_const _) t ht
  simp only [inner_zero_right,intervalIntegral.integral_zero,mul_zero,add_zero] at hw
  rw [intervalIntegral.integral_of_le ht.1] at hw
  have hc : (∫ r in Ioc 0 t, ‖curl Ω (b.w r)‖^2) ≤ ‖x‖^2 / (2 * ν) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * ν),mul_comm]
    exact (le_add_of_nonneg_left (sq_nonneg ‖b.U t‖)).trans_eq hw
  have hs : Icc 0 t ⊆ Icc 0 d := Icc_subset_Icc_right ht.2
  have hi : IntervalIntegrable (fun r => ‖b.w r‖^2) volume 0 t := by
    have hj : IntegrableOn (fun r => ‖b.w r‖^2) (Icc 0 d) :=
      b.energy.integrable_norm_pow (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hj.mono_set hs)
  have hb := Free.integrated_reconstruction h.curl_bijective
    (b.energy.mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans hs)))
  rw [referenceBound,Real.exp_le_exp,intervalIntegral.integral_add intervalIntegrable_const
    (hi.const_mul (4 * K^2 / ν)),intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le ht.1]
  refine add_le_add (ht.2.trans hdT) ?_
  rw [mul_assoc (4 * K^2 / ν)]
  exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _)))
    (by positivity)

end LocalizedBoundary
