module
public import SingleControl.CalibrationCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Scaling the error at a fixed cut depth -/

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

theorem exp_le_ratio (hδ : 0 < δ) (hρ : 0 < ρ) : exp (-(δ/ρ)) ≤ ρ/δ := by
  conv_rhs => rw [← inv_div]
  rw [exp_neg,inv_le_inv₀ (exp_pos _) (by positivity)]
  linarith [add_one_le_exp (δ/ρ)]

def comparisonConstant (B K : ℝ) :=
  (envelope B+B*K) + (B^2+B+B^2)*B*K + B*B*K + (B+B^2)*B*K

theorem error_bound (hB : 0 ≤ B) (hK : 0 ≤ K) (hδ : 0 < δ) (hℓ : 0 < ℓ) (hsmall : ℓ ≤ δ)
    (hs : ℓ ≤ θ^2) (hθ : θ ∈ Ioc (0:ℝ) 1) (hr : ρ = θ^6*ℓ) :
    error B K δ ℓ ρ ≤ comparisonConstant B K * θ^2 := by
  have ht := hθ.1
  have hx : θ^6 ≤ θ^2 := pow_le_pow_of_le_one ht.le hθ.2 (by norm_num)
  have hy : θ^6 ≤ 1 := pow_le_one₀ ht.le hθ.2
  have hρ : 0 < ρ := by rw [hr]; positivity
  have hρ' : ρ ≤ θ^2 := hr.trans_le ((mul_le_of_le_one_left hℓ.le hy).trans hs)
  have h₀ : exp (-(δ/ρ)) ≤ θ^2 := by
    apply (exp_le_ratio hδ hρ).trans
    rw [div_le_iff₀ hδ,hr]
    exact mul_le_mul hx hsmall hℓ.le (sq_nonneg _)

  have h₁ : B*ℓ*B + ρ*(B+B^2) ≤ θ^2*(B^2+B+B^2) := by
    have h := add_le_add (mul_le_mul_of_nonneg_right hs (sq_nonneg B))
      (mul_le_mul_of_nonneg_right hρ' (show 0 ≤ B+B^2 by positivity))
    linarith only [h]
  have h₂ : ρ^2*B*(B/ℓ^2)*K ≤ θ^2*(B*B*K) := by
    rw [hr,show (θ^6*ℓ)^2*B*(B/ℓ^2)*K = (θ^6*θ^6)*(B*B*K) by field_simp]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) hy).trans hx)
      (by positivity)
  have h₃ : ρ*(B+B^2)*(B/ℓ)*K ≤ θ^2*((B+B^2)*B*K) := by
    rw [hr,show θ^6*ℓ*(B+B^2)*(B/ℓ)*K = θ^6*((B+B^2)*B*K) by field_simp]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ envelope B+B*K by unfold envelope; positivity)
  unfold error cost comparisonConstant
  linarith only [h₄,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hB) hK,h₂,h₃]

end SingleControl.Calibration
