module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.PhysicalSpace
public import ControlFoundations.SobolevNorm

/-! # Physical Sobolev norms and scalar coordinates

The unit-period Fourier model with unscaled amplitude represents every
real physical Sobolev class. At period 2π, multiplying the model norm
by 2π accounts exactly for the change from probability to area measure.
Projection to the scalar component is a contraction at every order.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (Space)
set_option maxHeartbeats 850000

theorem physical_mem (m : ℕ) (v : Space m) : MemHs m (physical m v) :=
  SobolevNorm.memHs m ((PeriodRealSobolev.coordinate period_pos m).symm v.val)

/-- The full real Sobolev space, including nonzero means. -/
theorem physical_range_iff (m : ℕ) (u : L2) :
    (∃ v, physical m v = u) ↔ IsReal u ∧ MemHs m u := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨physical_real m v, physical_mem m v⟩
  · rintro ⟨hr, hm⟩
    obtain ⟨w, rfl⟩ := (SobolevNorm.memHs_iff m u).mp hm
    let v := PeriodRealSobolev.coordinate period_pos m w
    have hv : v ∈ RealSmoothSobolev.space m :=
      RealSobolevDensity.mem_space_of_isReal m v ((PeriodL2.isReal_pullback_iff period_pos _).mpr hr)
    exact ⟨⟨v,hv⟩, (PeriodL2.pullback period_pos).symm_apply_apply w.val⟩

theorem physical_norm (m : ℕ) (v : Space m) :
    hsNorm m (physical m v) = period * ‖v‖ := by
  let u := (PeriodRealSobolev.coordinate period_pos m).symm v.val
  refine (SobolevNorm.hsNorm_eq m u).trans ?_
  unfold PeriodRealSobolev.volumeNorm
  have h := PeriodRealSobolev.physicalNorm_two_pi m (Nat.cast_nonneg m) u
  refine congrArg (period * ·) (h.trans ?_)
  exact (PeriodRealSobolev.coordinateIsometry period_pos m).symm.norm_map v.val

theorem encode_scalar_zero (m : ℕ) (v : Space m) :
    encode (scalar m v) 0 = physical m v 0 := by
  apply Lp.ext
  filter_upwards [encode_zero (scalar m v), scalar_ae m v, physical_real m v 0] with q hq hr hc
  rw [hq, hr, Complex.conj_eq_iff_re.mp hc]

theorem encode_scalar (m : ℕ) (v : Space m) (h : physical m v 1 = 0) :
    encode (scalar m v) = physical m v := by
  ext1 i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact encode_scalar_zero m v
  · rw [encode_one, h]

theorem scalar_encode (m : ℕ) {v : Space m} {w : Scalar} (h : physical m v = encode w) :
    scalar m v = w := by
  apply Lp.ext
  filter_upwards [scalar_ae m v, encode_zero w] with q hq hw
  rw [hq, h, hw, Complex.ofReal_re]

private theorem scalar_term_le (m : ℕ) (v : Space m) (k : ℤ × ℤ) :
    hsTerm m (encode (scalar m v)) k ≤ hsTerm m (physical m v) k := by
  have hz : coeff (encode (scalar m v)) k 1 = 0 := by
    unfold coeff
    rw [encode_one]
    simp
  have he : coeff (encode (scalar m v)) k 0 = coeff (physical m v) k 0 := by
    unfold coeff
    rw [encode_scalar_zero]
  simp only [hsTerm, Fin.sum_univ_two, hz, he, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
  unfold waveSq
  positivity

theorem scalar_mem (m : ℕ) (v : Space m) : MemHs m (encode (scalar m v)) := by
  apply Summable.of_nonneg_of_le _ (scalar_term_le m v) (physical_mem m v)
  intro k
  unfold hsTerm waveSq
  positivity

theorem scalar_norm_le (m : ℕ) (v : Space m) :
    hsNorm m (encode (scalar m v)) ≤ period * ‖v‖ := by
  rw [← physical_norm m v]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ((scalar_mem m v).tsum_le_tsum (scalar_term_le m v) (physical_mem m v)))
    period_pos.le

end Planar.Linearised.Periodic
