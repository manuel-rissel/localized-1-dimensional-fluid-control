module
public import SingleControl.CalibrationTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Quadratic remainder in the physical pulse pairing -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

variable {θ : ℝ} {p : Preparation b} {g : Geometry q δ B} {v : Field}

variable {κ k M : ℝ} {H V : ℝ → ℝ}

open SingleControl.Pulse.Cartesian
open LocalizedBoundary.Spatial (Plane)
variable {A E S : Set Plane} {F : Plane → Plane} {f : Frame L} {ξ : Plane → ℝ}

variable {C N : ℝ} {U : ℝ → ℝ}

theorem quadratic_scaled (hℓ : 0 < ℓ) (hρ : 0 < ρ) (hs : ρ ≤ ℓ) (hδ : δ ≤ 1)
    (hκ : |κ| ≤ M) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hU : ∀ z > 0, |U z| ≤ C*exp (-z))
    (hh : ∀ d ≥ 0, |H d| ≤ N*(ℓ+d)^2) (hz : 0 < z) :
    |weightedDepth κ 1 ρ δ H z * U z| ≤ 16*(1+M)*N*C*ℓ^2*tail z := by
  have hm : 0 ≤ M := (abs_nonneg _).trans hκ
  have ht := tail_pos z
  unfold weightedDepth
  by_cases hj : z ∈ Icc 0 (δ/ρ)
  · have hd := mul_pos hρ hz
    have htop : ρ*z ≤ 1 :=
      ((mul_comm _ _).trans_le ((le_div_iff₀ hρ).mp hj.2)).trans hδ
    have hJ : |1-κ*(ρ*z)| ≤ 1+M := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one,abs_mul,abs_of_pos hd]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hκ hd.le).trans
        (mul_le_of_le_one_right hm htop))
    have he : ℓ+ρ*z ≤ ℓ*(1+z) := by linarith [mul_le_mul_of_nonneg_right hs hz.le]
    have hW := (hh _ hd.le).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) he 2) hN)
    rw [indicator_of_mem hj,div_one,abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul hJ hW (abs_nonneg _) (by positivity)) (hU z hz)
      (abs_nonneg _) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (fast hz.le)
      (show 0 ≤ (1+M)*N*C*ℓ^2 by positivity)]
  rw [indicator_of_notMem hj,zero_mul,abs_zero]
  positivity

theorem quadratic_integral (hℓ : 0 < ℓ) (hρ : 0 < ρ) (hs : ρ ≤ ℓ) (hδ : δ ≤ 1)
    (hκ : |κ| ≤ M) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hU : ∀ z > 0, |actual v e ρ δ s z| ≤ C*exp (-z))
    (hh : ∀ d ≥ 0, |H d| ≤ N*(ℓ+d)^2) :
    |∫ d in Ioo (0:ℝ) δ, (1-κ*d)*H d*v e s d| ≤ 32*(1+M)*N*C*ℓ^2 := by
  have he := rescale_column v κ e s 1 δ H hρ
  rw [div_one] at he
  rw [he,← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le
    (tail_integrable.const_mul (16*(1+M)*N*C*ℓ^2)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      using quadratic_scaled hℓ hρ hs hδ hκ hC hN hU hh hz.out
  rw [integral_const_mul,tail_total]
  exact le_of_eq (by ring)

end SingleControl.Calibration
