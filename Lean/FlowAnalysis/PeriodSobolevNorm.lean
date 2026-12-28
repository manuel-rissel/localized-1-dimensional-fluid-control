module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodFourier

@[expose] public section

/-!
# The physical Fourier Sobolev norm for period L

The coefficients are the actual normalized Haar integrals already proved
in `PeriodFourier`. Here the weight uses the physical frequency `2π k/L`.
Summability and two-sided equivalence with the coordinate realization are
proved, with explicit constants depending only on the period and order.
No norm is identified by naming alone.
-/

noncomputable section

namespace FlowAnalysis.PeriodSobolevNorm

open PeriodGeometry PeriodFourier FourierLeray TorusSobolev SobolevScale
open scoped ENNReal

def weight (L : ℝ) (m : ℕ) (k : Frequency) : ℝ :=
  (1 + (2 * Real.pi / L) ^ 2 * squaredFrequency k) ^ ((m : ℝ) / 2)

def upper (L : ℝ) (m : ℕ) : ℝ :=
  (max 1 ((2 * Real.pi / L) ^ 2)) ^ ((m : ℝ) / 2)

def lower (L : ℝ) (m : ℕ) : ℝ :=
  (min 1 ((2 * Real.pi / L) ^ 2)) ^ ((m : ℝ) / 2)

theorem weight_pos (L : ℝ) (m : ℕ) (k : Frequency) : 0 < weight L m k := by
  apply Real.rpow_pos_of_pos
  have := squaredFrequency_nonneg k
  positivity

theorem upper_pos (L : ℝ) (m : ℕ) : 0 < upper L m := by
  apply Real.rpow_pos_of_pos
  exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem lower_pos {L : ℝ} (hL : 0 < L) (m : ℕ) : 0 < lower L m := by
  apply Real.rpow_pos_of_pos
  apply lt_min zero_lt_one
  exact sq_pos_of_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) hL)

theorem weight_le (L : ℝ) (m : ℕ) (k : Frequency) :
    weight L m k ≤ upper L m * sobolevWeight (m : ℝ) k := by
  have hs := squaredFrequency_nonneg k
  have h₁ := le_max_left (1 : ℝ) ((2 * Real.pi / L) ^ 2)
  have h₂ := le_max_right (1 : ℝ) ((2 * Real.pi / L) ^ 2)
  have hb : 1 + (2 * Real.pi / L) ^ 2 * squaredFrequency k ≤
      max 1 ((2 * Real.pi / L) ^ 2) * (1 + squaredFrequency k) := by
    nlinarith [mul_le_mul_of_nonneg_right h₂ hs]
  unfold weight upper sobolevWeight
  rw [← Real.mul_rpow (by positivity : 0 ≤ max 1 ((2 * Real.pi / L) ^ 2))
    (by linarith : 0 ≤ 1 + squaredFrequency k)]
  exact Real.rpow_le_rpow (by positivity) hb (by positivity)

theorem lower_weight_le (L : ℝ) (m : ℕ) (k : Frequency) :
    lower L m * sobolevWeight (m : ℝ) k ≤ weight L m k := by
  have hs := squaredFrequency_nonneg k
  have h₁ := min_le_left (1 : ℝ) ((2 * Real.pi / L) ^ 2)
  have h₂ := min_le_right (1 : ℝ) ((2 * Real.pi / L) ^ 2)
  have hb : min 1 ((2 * Real.pi / L) ^ 2) * (1 + squaredFrequency k) ≤
      1 + (2 * Real.pi / L) ^ 2 * squaredFrequency k := by
    nlinarith [mul_le_mul_of_nonneg_right h₂ hs]
  unfold weight lower sobolevWeight
  rw [← Real.mul_rpow (by positivity : 0 ≤ min 1 ((2 * Real.pi / L) ^ 2))
    (by linarith : 0 ≤ 1 + squaredFrequency k)]
  exact Real.rpow_le_rpow (by positivity) hb (by positivity)

theorem weighted_coefficient_norm {L : ℝ} (hL : 0 < L) (m : ℕ)
    (u : Field L) (k : Frequency) :
    ‖(weight L m k : ℂ) • coefficient hL u k‖ = weight L m k * ‖coefficient hL u k‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos L m k)]

theorem weighted_memℓp {L : ℝ} (hL : 0 < L) (m : ℕ) (u : Field L) :
    Memℓp (fun k => (weight L m k : ℂ) • coefficient hL u k) 2 := by
  apply memℓp_gen
  apply Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k => ?_) ((lp.memℓp (upper L m • weighted (m : ℝ) (realize hL m u))).summable
      (by norm_num))
  apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
  rw [weighted_coefficient_norm]
  simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (upper_pos L m), TorusSobolev.weighted_apply, Complex.norm_real,
    abs_of_pos (sobolevWeight_pos (m : ℝ) k)]
  rw [coefficient_pullback hL u m]
  simpa only [mul_assoc, PeriodFourier.realize, LinearMap.comp_apply] using mul_le_mul_of_nonneg_right (weight_le L m k)
    (norm_nonneg (TorusFourier.fourier (realize hL m u).val k))

/-- A genuine square-summable family of the actual physical Fourier coefficients. -/
def weightedCoefficients {L : ℝ} (hL : 0 < L) (m : ℕ) (u : Field L) : FourierL2 :=
  ⟨fun k => (weight L m k : ℂ) • coefficient hL u k, weighted_memℓp hL m u⟩

/-- The normalized physical H^m Fourier norm, using frequencies 2πk/L. -/
def norm {L : ℝ} (hL : 0 < L) (m : ℕ) (u : Field L) : ℝ :=
  ‖weightedCoefficients hL m u‖

theorem norm_sq_eq {L : ℝ} (hL : 0 < L) (m : ℕ) (u : Field L) :
    norm hL m u ^ 2 =
      ∑' k, ‖(weight L m k : ℂ) • coefficient hL u k‖ ^ 2 :=
  FourierTranspose.norm_sq_eq_tsum _

theorem norm_le_coordinate {L : ℝ} (hL : 0 < L) (m : ℕ) (u : Field L) :
    norm hL m u ≤ upper L m * ‖realize hL m u‖ := by
  have hh : ‖weightedCoefficients hL m u‖ ≤
      ‖upper L m • weighted (m : ℝ) (realize hL m u)‖ := by
    apply fourierL2_norm_le
    intro k
    change ‖(weight L m k : ℂ) • coefficient hL u k‖ ≤ _
    rw [weighted_coefficient_norm]
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (upper_pos L m), TorusSobolev.weighted_apply, Complex.norm_real,
      abs_of_pos (sobolevWeight_pos (m : ℝ) k)]
    rw [coefficient_pullback hL u m]
    simpa only [mul_assoc, PeriodFourier.realize, LinearMap.comp_apply] using mul_le_mul_of_nonneg_right (weight_le L m k)
      (norm_nonneg (TorusFourier.fourier (realize hL m u).val k))
  simpa only [norm, norm_eq_weighted, norm_smul, Real.norm_eq_abs, abs_of_pos (upper_pos L m)] using hh

theorem lower_coordinate_le_norm {L : ℝ} (hL : 0 < L) (m : ℕ) (u : Field L) :
    lower L m * ‖realize hL m u‖ ≤ norm hL m u := by
  have hh : ‖lower L m • weighted (m : ℝ) (realize hL m u)‖ ≤
      ‖weightedCoefficients hL m u‖ := by
    apply fourierL2_norm_le
    intro k
    change _ ≤ ‖(weight L m k : ℂ) • coefficient hL u k‖
    rw [weighted_coefficient_norm]
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (lower_pos hL m), TorusSobolev.weighted_apply, Complex.norm_real,
      abs_of_pos (sobolevWeight_pos (m : ℝ) k)]
    rw [coefficient_pullback hL u m]
    simpa only [mul_assoc, PeriodFourier.realize, LinearMap.comp_apply] using mul_le_mul_of_nonneg_right (lower_weight_le L m k)
      (norm_nonneg (TorusFourier.fourier (realize hL m u).val k))
  simpa only [norm, norm_eq_weighted, norm_smul, Real.norm_eq_abs, abs_of_pos (lower_pos hL m)] using hh

theorem norm_rescale_le {L : ℝ} (hL : 0 < L) (m : ℕ)
    (v : RealSmoothSobolev.SmoothField) :
    norm hL m (rescale hL v) ≤ upper L m * L * ‖RealSmoothSobolev.realize m v‖ := by
  have hh := norm_le_coordinate hL m (rescale hL v)
  rw [realize_rescale, norm_smul, Real.norm_eq_abs, abs_of_pos hL] at hh
  simpa only [mul_assoc] using hh

/-- At period 2π the physical frequencies are exactly the integer frequencies. -/
theorem weight_two_pi (m : ℕ) (k : Frequency) :
    weight (2 * Real.pi) m k = sobolevWeight (m : ℝ) k := by
  simp only [weight, div_self (by positivity : 2 * Real.pi ≠ 0), one_pow, one_mul,
    sobolevWeight]

theorem norm_two_pi_eq_coordinate (m : ℕ) (u : PeriodGeometry.Field (2 * Real.pi)) :
    norm (by positivity : 0 < 2 * Real.pi) m u =
      ‖realize (by positivity : 0 < 2 * Real.pi) m u‖ := by
  have hu := norm_le_coordinate (by positivity : 0 < 2 * Real.pi) m u
  have hl := lower_coordinate_le_norm (by positivity : 0 < 2 * Real.pi) m u
  have hC : upper (2 * Real.pi) m = 1 ∧ lower (2 * Real.pi) m = 1 := by
    simp only [upper, lower, div_self (by positivity : 2 * Real.pi ≠ 0), one_pow,
      max_self, min_self, Real.one_rpow, and_self]
  rw [hC.1, one_mul] at hu
  rw [hC.2, one_mul] at hl
  exact le_antisymm hu hl

theorem norm_two_pi_rescale (m : ℕ) (v : RealSmoothSobolev.SmoothField) :
    norm (by positivity : 0 < 2 * Real.pi) m
        (rescale (by positivity : 0 < 2 * Real.pi) v) =
      (2 * Real.pi) * ‖RealSmoothSobolev.realize m v‖ := by
  rw [norm_two_pi_eq_coordinate, realize_rescale, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]

end FlowAnalysis.PeriodSobolevNorm
