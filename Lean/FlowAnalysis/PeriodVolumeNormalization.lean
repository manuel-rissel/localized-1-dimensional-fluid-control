module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodSobolevNorm

@[expose] public section

/-!
# Ordinary spatial volume versus normalized Haar on the period-L torus

The ordinary measure is the actual product of the canonical additive-circle
volume measures. It has total mass L² and is proved to equal L² times the
normalized Haar measure. Consequently ordinary L2 norms acquire the factor
L in dimension two. The ordinary Fourier Sobolev normalization is stated
explicitly and agrees with that actual volume integral at order zero.
-/

noncomputable section

namespace FlowAnalysis.PeriodVolumeNormalization

open MeasureTheory PeriodGeometry PeriodFourier PeriodSobolevNorm FourierLeray TorusSobolev
open scoped ENNReal

/-- The usual product volume, with no probability normalization imposed. -/
def volume {L : ℝ} (hL : 0 < L) : Measure (PeriodGeometry.Torus L) := by
  letI : Fact (0 < L) := ⟨hL⟩
  exact Measure.pi (fun _ : Fin 2 => (MeasureTheory.volume : Measure (AddCircle L)))

theorem volume_eq_smul_haar {L : ℝ} (hL : 0 < L) :
    volume hL = ENNReal.ofReal (L ^ 2) • PeriodFourier.haar hL := by
  let : Fact (0 < L) := ⟨hL⟩
  change Measure.pi (fun _ : Fin 2 => (MeasureTheory.volume : Measure (AddCircle L))) = _
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, PeriodFourier.haar, Measure.pi_pi]
  simp only [Fin.prod_univ_two, smul_eq_mul]
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_pow hL.le]
  ring

theorem volume_univ {L : ℝ} (hL : 0 < L) : volume hL Set.univ = ENNReal.ofReal (L ^ 2) := by
  rw [volume_eq_smul_haar, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]

theorem integral_volume {L : ℝ} (hL : 0 < L) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : PeriodGeometry.Torus L → E) :
    (∫ q, f q ∂volume hL) = L ^ 2 • ∫ q, f q ∂PeriodFourier.haar hL := by
  rw [volume_eq_smul_haar, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg L)]

/-- The probability-normalized physical Fourier norm really reduces to
the coordinate L2 norm at order zero, for every positive period. -/
theorem norm_zero_eq_coordinate {L : ℝ} (hL : 0 < L) (u : PeriodGeometry.Field L) :
    PeriodSobolevNorm.norm hL 0 u = ‖PeriodFourier.realize hL 0 u‖ := by
  have hu := norm_le_coordinate hL 0 u
  have hl := lower_coordinate_le_norm hL 0 u
  simp only [upper, lower, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul] at hu hl
  exact le_antisymm hu hl

/-- Fourier Sobolev norm with the ordinary volume normalization.
The coefficient integrals themselves retain their conventional averaged normalization. -/
def volumeNorm {L : ℝ} (hL : 0 < L) (m : ℕ) (u : PeriodGeometry.Field L) : ℝ :=
  L * PeriodSobolevNorm.norm hL m u

theorem volumeNorm_zero_sq_integral {L : ℝ} (hL : 0 < L) (u : PeriodGeometry.Field L) :
    volumeNorm hL 0 u ^ 2 =
      ∫ q, ‖vectorQuotient hL u q‖ ^ 2 ∂volume hL := by
  rw [volumeNorm, mul_pow, norm_zero_eq_coordinate, norm_zero_sq_integral,
    integral_volume, smul_eq_mul]

theorem volumeNorm_rescale_zero {L : ℝ} (hL : 0 < L)
    (v : RealSmoothSobolev.SmoothField) :
    volumeNorm hL 0 (rescale hL v) = L ^ 2 * ‖RealSmoothSobolev.realize 0 v‖ := by
  rw [volumeNorm, norm_zero_eq_coordinate, realize_rescale, norm_smul,
    Real.norm_eq_abs, abs_of_pos hL, pow_two, mul_assoc]

/-- At the original period 2π, the ordinary Hm norm has the exact factor (2π)². -/
theorem volumeNorm_two_pi_rescale (m : ℕ) (v : RealSmoothSobolev.SmoothField) :
    volumeNorm (by positivity : 0 < 2 * Real.pi) m
        (rescale (by positivity : 0 < 2 * Real.pi) v) =
      (2 * Real.pi) ^ 2 * ‖RealSmoothSobolev.realize m v‖ := by
  rw [volumeNorm, norm_two_pi_rescale, pow_two, mul_assoc]
  ring

theorem volumeNorm_lt_iff {L : ℝ} (hL : 0 < L) (m : ℕ)
    (u : PeriodGeometry.Field L) (ε : ℝ) :
    volumeNorm hL m u < ε ↔ PeriodSobolevNorm.norm hL m u < ε / L := by
  rw [lt_div_iff₀ hL, volumeNorm, mul_comm]

end FlowAnalysis.PeriodVolumeNormalization
