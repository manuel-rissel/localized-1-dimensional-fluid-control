module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodSobolevNorm

@[expose] public section

/-!
# Physical Fourier weights at nonnegative real order

The coefficient at frequency `k` is weighted by the actual physical
frequency `2π k/L`.  These estimates extend the natural-order
calculation to every nonnegative real order and every actual Sobolev class.
The coordinate norm and the physical norm are kept explicitly distinct.
-/

noncomputable section

namespace FlowAnalysis.PeriodRealWeights

open FourierLeray TorusFourier TorusSobolev SobolevScale
open scoped ENNReal

def weight (L r : ℝ) (k : Frequency) : ℝ :=
  (1 + (2 * Real.pi / L) ^ 2 * squaredFrequency k) ^ (r / 2)

def upper (L r : ℝ) : ℝ :=
  (max 1 ((2 * Real.pi / L) ^ 2)) ^ (r / 2)

def lower (L r : ℝ) : ℝ :=
  (min 1 ((2 * Real.pi / L) ^ 2)) ^ (r / 2)

theorem weight_pos (L r : ℝ) (k : Frequency) : 0 < weight L r k := by
  apply Real.rpow_pos_of_pos
  have := squaredFrequency_nonneg k
  positivity

theorem upper_pos (L r : ℝ) : 0 < upper L r := by
  apply Real.rpow_pos_of_pos
  exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem lower_pos {L : ℝ} (hL : 0 < L) (r : ℝ) : 0 < lower L r := by
  apply Real.rpow_pos_of_pos
  apply lt_min zero_lt_one
  exact sq_pos_of_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) hL)

theorem weight_le (L r : ℝ) (hr : 0 ≤ r) (k : Frequency) :
    weight L r k ≤ upper L r * sobolevWeight r k := by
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

theorem lower_weight_le (L r : ℝ) (hr : 0 ≤ r) (k : Frequency) :
    lower L r * sobolevWeight r k ≤ weight L r k := by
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

theorem coefficient_norm (L r : ℝ) (u : Sobolev r) (k : Frequency) :
    ‖(weight L r k : ℂ) • fourier u.val k‖ =
      weight L r k * ‖fourier u.val k‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos L r k)]

theorem weighted_memℓp (L r : ℝ) (hr : 0 ≤ r) (u : Sobolev r) :
    Memℓp (fun k => (weight L r k : ℂ) • fourier u.val k) 2 := by
  apply memℓp_gen
  apply Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k => ?_) ((lp.memℓp (upper L r • weighted r u)).summable (by norm_num))
  apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
  rw [coefficient_norm]
  simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (upper_pos L r), weighted_apply, Complex.norm_real,
    abs_of_pos (sobolevWeight_pos r k)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (weight_le L r hr k)
    (norm_nonneg (fourier u.val k))

def coefficients (L r : ℝ) (hr : 0 ≤ r) (u : Sobolev r) : FourierL2 :=
  ⟨fun k => (weight L r k : ℂ) • fourier u.val k, weighted_memℓp L r hr u⟩

/-- The physical-frequency condition characterizes the entire intended
Sobolev space, including arbitrary rough L2 fields. -/
theorem hasOrder_iff_weighted {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r)
    (u : TorusL2) :
    HasOrder r u ↔ Memℓp (fun k => (weight L r k : ℂ) • fourier u k) 2 := by
  constructor
  · intro hu
    exact weighted_memℓp L r hr ⟨u, hu⟩
  · intro hu
    let v : FourierL2 := ⟨fun k => (weight L r k : ℂ) • fourier u k, hu⟩
    change Memℓp (fun k => (sobolevWeight r k : ℂ) • fourier u k) 2
    apply memℓp_gen
    apply Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _)
      (fun k => ?_) ((lp.memℓp ((lower L r)⁻¹ • v)).summable (by norm_num))
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
    change ‖(sobolevWeight r k : ℂ) • fourier u k‖ ≤
      ‖(lower L r)⁻¹ • ((weight L r k : ℂ) • fourier u k)‖
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sobolevWeight_pos r k), abs_of_pos (weight_pos L r k),
      abs_of_pos (inv_pos.mpr (lower_pos hL r))]
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ (lower_pos hL r)).mpr
    calc
      (sobolevWeight r k * ‖fourier u k‖) * lower L r =
          (lower L r * sobolevWeight r k) * ‖fourier u k‖ := by ring
      _ ≤ weight L r k * ‖fourier u k‖ :=
        mul_le_mul_of_nonneg_right (lower_weight_le L r hr k) (norm_nonneg _)

def norm (L r : ℝ) (hr : 0 ≤ r) (u : Sobolev r) : ℝ :=
  ‖coefficients L r hr u‖

theorem norm_sq_eq (L r : ℝ) (hr : 0 ≤ r) (u : Sobolev r) :
    norm L r hr u ^ 2 = ∑' k, ‖(weight L r k : ℂ) • fourier u.val k‖ ^ 2 :=
  FourierTranspose.norm_sq_eq_tsum _

theorem norm_le_coordinate (L r : ℝ) (hr : 0 ≤ r) (u : Sobolev r) :
    norm L r hr u ≤ upper L r * ‖u‖ := by
  have hh : ‖coefficients L r hr u‖ ≤ ‖upper L r • weighted r u‖ := by
    apply fourierL2_norm_le
    intro k
    change ‖(weight L r k : ℂ) • fourier u.val k‖ ≤ _
    rw [coefficient_norm]
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (upper_pos L r), weighted_apply, Complex.norm_real,
      abs_of_pos (sobolevWeight_pos r k)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (weight_le L r hr k)
      (norm_nonneg (fourier u.val k))
  simpa only [norm, norm_eq_weighted, norm_smul, Real.norm_eq_abs, abs_of_pos (upper_pos L r)] using hh

theorem lower_coordinate_le_norm {L : ℝ} (hL : 0 < L)
    (r : ℝ) (hr : 0 ≤ r) (u : Sobolev r) :
    lower L r * ‖u‖ ≤ norm L r hr u := by
  have hh : ‖lower L r • weighted r u‖ ≤ ‖coefficients L r hr u‖ := by
    apply fourierL2_norm_le
    intro k
    change _ ≤ ‖(weight L r k : ℂ) • fourier u.val k‖
    rw [coefficient_norm]
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (lower_pos hL r), weighted_apply, Complex.norm_real,
      abs_of_pos (sobolevWeight_pos r k)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (lower_weight_le L r hr k)
      (norm_nonneg (fourier u.val k))
  simpa only [norm, norm_eq_weighted, norm_smul, Real.norm_eq_abs, abs_of_pos (lower_pos hL r)] using hh

theorem weight_two_pi (r : ℝ) (k : Frequency) :
    weight (2 * Real.pi) r k = sobolevWeight r k := by
  simp only [weight, div_self (by positivity : 2 * Real.pi ≠ 0), one_pow,
    one_mul, sobolevWeight]

theorem norm_two_pi (r : ℝ) (hr : 0 ≤ r) (u : Sobolev r) :
    norm (2 * Real.pi) r hr u = ‖u‖ := by
  have he : coefficients (2 * Real.pi) r hr u = weighted r u := by
    apply lp.ext
    funext k
    exact congrArg (fun a : ℝ => (a : ℂ) • fourier u.val k) (weight_two_pi r k)
  exact congrArg (fun z : FourierL2 => ‖z‖) he

theorem norm_zero (L : ℝ) (u : Sobolev 0) : norm L 0 le_rfl u = ‖u.val‖ := by
  have he : coefficients L 0 le_rfl u = fourier u.val := by
    apply lp.ext
    funext k
    simp [coefficients, weight]
  rw [norm, he, fourier.norm_map]

end FlowAnalysis.PeriodRealWeights
