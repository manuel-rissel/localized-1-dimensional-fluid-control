module
public import SingleControl.PeriodicQuantitativeComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # An interpolation bound for two factors sharing derivatives -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

open TorusSobolev TorusFourier FourierLeray FourierSobolevEnergy
open TorusSmooth SmoothSobolev SobolevLens PhysicalStress CoreTransportSobolev
open SobolevScale SobolevProduct SobolevProductSplits SobolevProductEstimates
open PhysicalHighEnergy SharpNonlinearEnergy
open BoundedDerivative SobolevDerivativeBounds
open ControlFoundations.ForcedHighCauchy

private theorem split_sums {f a b g c d : Frequency → ℝ}
    (hf : Summable f) (hg : Summable g) (ha : Summable a) (hb : Summable b)
    (hc : Summable c) (hd : Summable d)
    (h : ∀ i k, f i * g k ≤ a i * c k + b i * d k) :
    (∑' i, f i) * (∑' i, g i) ≤
      (∑' i, a i) * (∑' i, c i) + (∑' i, b i) * (∑' i, d i) := by
  have hi (i : Frequency) :
      f i * (∑' k, g k) ≤ a i * (∑' k, c k) + b i * (∑' k, d k) := by
    have he := (hg.mul_left (f i)).tsum_le_tsum (h i)
      ((hc.mul_left (a i)).add (hd.mul_left (b i)))
    rwa [(hc.mul_left (a i)).tsum_add (hd.mul_left (b i)),
      tsum_mul_left,tsum_mul_left,tsum_mul_left] at he
  have he := (hf.mul_right (∑' k, g k)).tsum_le_tsum hi
    ((ha.mul_right (∑' k, c k)).add (hb.mul_right (∑' k, d k)))
  rwa [(ha.mul_right _).tsum_add (hb.mul_right _),
    tsum_mul_right,tsum_mul_right,tsum_mul_right] at he

private theorem weights {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    {a b m : ℕ} (h : a + b + 2 ≤ m) :
    x^(a+2) * y^(b+2) ≤ x^m * y^2 + x^2 * y^m := by
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hy' : 0 ≤ y := zero_le_one.trans hy
  rw [pow_add,pow_add]
  rcases le_total x y with hxy|hxy
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ y^a * x^2 * (y^b * y^2) := by gcongr
      _ = x^2 * y^(a+b+2) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := by gcongr
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ ≤ x^a * x^2 * (x^b * y^2) := by gcongr
      _ = x^(a+b+2) * y^2 := by rw [pow_add,pow_add]; ring
      _ ≤ _ := by gcongr

def mixed (m : ℕ) (u v : SmoothVector) :=
  ‖ofSmoothVector m u‖ * ‖ofSmoothVector 2 v‖ +
    ‖ofSmoothVector 2 u‖ * ‖ofSmoothVector m v‖

theorem mixed_nonneg (m : ℕ) (u v : SmoothVector) : 0 ≤ mixed m u v := by
  unfold mixed
  positivity

theorem sharing (u v : SmoothVector) {a b m : ℕ} (h : a + b + 2 ≤ m) :
    ‖ofSmoothVector (a+2) u‖ * ‖ofSmoothVector (b+2) v‖ ≤ mixed m u v := by
  let X (n : ℕ) (w : SmoothVector) := weighted (n:ℝ) (ofSmoothVector n w)
  have he (n : ℕ) (w : SmoothVector) (k : Frequency) :
      ‖X n w k‖^2 = (1 + squaredFrequency k)^n * ‖fourier (vectorL2 w) k‖^2 := by
    simp only [X,weighted_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sobolevWeight_pos _ _),mul_pow,sobolevWeight_nat_sq,ofSmoothVector_underlying]
  have hf := fun n w => FourierTranspose.square_summable (X n w)
  have hp := split_sums (hf (a+2) u) (hf (b+2) v) (hf m u) (hf 2 u)
    (hf 2 v) (hf m v) (fun i k => by
      simp only [he]
      have h₀ := weights (le_add_of_nonneg_right (squaredFrequency_nonneg i) : (1:ℝ) ≤ _)
        (le_add_of_nonneg_right (squaredFrequency_nonneg k) : (1:ℝ) ≤ _) h
      have h₁ := mul_le_mul_of_nonneg_right h₀ (mul_nonneg
        (sq_nonneg ‖fourier (vectorL2 u) i‖) (sq_nonneg ‖fourier (vectorL2 v) k‖))
      linarith only [h₁])
  simp only [← FourierTranspose.norm_sq_eq_tsum] at hp
  apply le_of_sq_le_sq _ (mixed_nonneg m u v)
  rw [mul_pow]
  refine hp.trans ?_
  unfold mixed
  rw [add_sq,mul_pow,mul_pow]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

end SingleControl.PeriodicQuantitative
