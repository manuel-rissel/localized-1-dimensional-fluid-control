module
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weights annihilating positive moments at dyadic nodes

Normalize the coefficients of a power series satisfying
F(2z) = (1 − z) F(z). The equation forces zeros at 2, 4, 8, …
and grouping consecutive terms shows that F(1) is positive.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary.Seeley
open Filter

private def b : ℕ → ℝ
  | 0 => 1
  | n + 1 => b n / (1 - 2 ^ (n + 1))

private theorem power_gt (n : ℕ) : 1 < (2:ℝ) ^ (n+1) :=
  one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)

private theorem summable_series (z : ℝ) : Summable (fun n => b n * z ^ n) := by
  apply summable_of_ratio_norm_eventually_le (show (1/2:ℝ) < 1 by norm_num)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
    (eventually_ge_atTop (1 + 2 * ‖z‖))] with n hn
  have hd := power_gt n
  have h : ‖z‖ ≤ 1/2 * ‖1 - (2:ℝ) ^ (n+1)‖ := by
    rw [Real.norm_eq_abs (1 - _),abs_of_neg (sub_neg.mpr hd),pow_succ]
    linarith [norm_nonneg z]
  rw [b, pow_succ z, norm_mul, norm_div, norm_mul, norm_mul, div_mul_eq_mul_div,
    div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hd.ne))]
  linarith only [mul_le_mul_of_nonneg_left h
    (mul_nonneg (norm_nonneg (b n)) (norm_nonneg (z ^ n)))]

private def F (z : ℝ) := ∑' n : ℕ, b n * z ^ n

private theorem doubling (z : ℝ) : F (2*z) = (1-z) * F z := by
  let f : ℕ → ℝ := fun n => b n * z ^ n - b n * (2*z) ^ n
  have h (n : ℕ) : f (n+1) = z * (b n * z ^ n) := by
    dsimp [f]
    rw [mul_pow,← mul_assoc (b (n + 1)),← sub_mul]
    have hb : b (n+1) * (1 - 2 ^ (n+1)) = b n := by
      rw [b,div_mul_cancel₀ _ (sub_ne_zero.mpr (power_gt n).ne)]
    rw [show b (n+1) - b (n+1) * 2 ^ (n+1) = b n by linarith only [hb],pow_succ]
    ring
  have hs : HasSum (fun n => f (n+1)) (z * F z) :=
    ((summable_series z).hasSum.mul_left z).congr_fun h
  have hf : HasSum f (z * F z) := by
    simpa [f] using (hasSum_nat_add_iff (f := f) 1).mp hs
  have he : F z - F (2*z) = z * F z :=
    ((summable_series z).hasSum.sub (summable_series (2*z)).hasSum).unique hf
  linarith only [he]

private theorem even_pos (n : ℕ) : 0 < b (2*n) := by
  induction n with
  | zero => norm_num [b]
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n + 2 = 2*n+1+1 from rfl,b,b]
    exact div_pos_of_neg_of_neg
      (div_neg_of_pos_of_neg ih (sub_neg.mpr (power_gt _))) (sub_neg.mpr (power_gt _))

private theorem value_pos : 0 < F 1 := by
  have hs : Summable b := by simpa using summable_series 1
  have he : Summable (fun n => b (2*n)) :=
    hs.comp_injective (mul_right_injective₀ (by norm_num : (2:ℕ) ≠ 0))
  have ho : Summable (fun n => b (2*n+1)) :=
    hs.comp_injective (fun _ _ h => Nat.mul_left_cancel (by norm_num : 0 < 2)
      (Nat.add_right_cancel h))
  have hpair (n : ℕ) : 0 ≤ b (2*n) + b (2*n+1) := by
    have hd : (2:ℝ) ≤ 2 ^ (2*n+1) := by
      simpa using pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num)
        (show 1 ≤ 2*n+1 by omega)
    rw [b,add_comm,← neg_le_iff_add_nonneg, le_div_iff_of_neg (sub_neg.mpr (power_gt _))]
    linarith only [mul_le_mul_of_nonneg_left hd (even_pos n).le]
  have hp := (he.add ho).tsum_pos hpair 1 (by norm_num [b])
  have hsum : HasSum b ((∑' n, b (2*n)) + ∑' n, b (2*n+1)) :=
    HasSum.even_add_odd he.hasSum ho.hasSum
  rw [he.tsum_add ho,← hsum.tsum_eq] at hp
  simpa [F] using hp

private theorem dyadic_zero (k : ℕ) : F (2 ^ (k+1)) = 0 := by
  induction k with
  | zero => simpa using doubling 1
  | succ k ih => rw [pow_succ' (2:ℝ) (k+1),doubling,ih,mul_zero]

theorem positive_weights :
    ∃ a : ℕ → ℝ, ∀ k : ℕ, HasSum (fun n : ℕ => a n * ((2:ℝ)^(n+1))^k)
      (if k = 0 then 1 else 0) := by
  refine ⟨fun n => b n / F 1,fun k => ?_⟩
  have he : (2:ℝ)^k / F 1 * F (2^k) = (if k = 0 then 1 else 0) := by
    cases k with
    | zero => simp [value_pos.ne']
    | succ k => simp [dyadic_zero]
  rw [← he]
  apply ((summable_series ((2:ℝ)^k)).hasSum.mul_left (2^k / F 1)).congr_fun
  intro n
  rw [pow_succ, mul_pow, ← pow_mul, mul_comm n k, pow_mul]
  ring

end LocalizedBoundary.Seeley
