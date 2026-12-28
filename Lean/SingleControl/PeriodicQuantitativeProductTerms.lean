module
public import SingleControl.PeriodicQuantitativeProductWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Termwise tame bound for the differentiated tensor product -/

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

def unitCost := 2 * embeddingConstant + SobolevH1Product.productConstant

theorem unitCost_nonneg : 0 ≤ unitCost :=
  add_nonneg (mul_nonneg zero_le_two embeddingConstant_nonneg) SobolevH1Product.productConstant_nonneg

def tensorCost (m : ℕ) := unitCost * derivativeFactor m ^ 2

theorem tensorCost_nonneg (m : ℕ) : 0 ≤ tensorCost m :=
  mul_nonneg unitCost_nonneg (sq_nonneg _)

private theorem one_term {x y a b c : ℝ} (m : ℕ) (u v : SmoothVector)
    (_hc : 0 ≤ c) (hc' : c ≤ unitCost) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ derivativeFactor m * a) (hy' : y ≤ derivativeFactor m * b)
    (he : a*b ≤ mixed m u v) :
    c*x*y ≤ tensorCost m * mixed m u v := by
  calc
    _ ≤ unitCost * (derivativeFactor m * a) * (derivativeFactor m * b) := by
      exact mul_le_mul (mul_le_mul hc' hx' hx unitCost_nonneg) hy' hy
        (mul_nonneg unitCost_nonneg (hx.trans hx'))
    _ = tensorCost m * (a*b) := by unfold tensorCost; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (tensorCost_nonneg _)

theorem word_factor (u : SmoothVector) (xs : List (Fin 2)) (r n m : ℕ)
    (he : r + xs.length ≤ n) (hn : n ≤ m) :
    ‖ofSmoothVector r (vectorDerivativeWord u xs)‖ ≤ derivativeFactor m * ‖ofSmoothVector n u‖ :=
  (norm_word_le_order n r u xs he).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three]) hn) (norm_nonneg _))

theorem term_bound (m : ℕ) (hm : 2 ≤ m) (u v : SmoothVector) (i : Fin 2)
    (xs ys : List (Fin 2)) (h : xs.length + ys.length ≤ m) :
    ‖vectorL2 (componentProduct (vectorDerivativeWord u xs) (vectorDerivativeWord v ys) i)‖ ≤
      tensorCost m * mixed m u v := by
  have hc := embeddingConstant_nonneg
  have hp := SobolevH1Product.productConstant_nonneg
  by_cases hx : xs.length = 0
  · refine (SobolevProduct.componentProduct_L2_norm_le _ _ i).trans ?_
    refine one_term m u v hc (by unfold unitCost; linarith)
      (norm_nonneg _) (norm_nonneg _) (word_factor u xs 2 2 m (by omega) hm)
      (norm_word_L2_le_order m v ys (by omega)) ?_
    exact le_add_of_nonneg_left (by positivity)
  by_cases hy : ys.length = 0
  · refine (SobolevProduct.componentProduct_L2_norm_le_swap _ _ i).trans ?_
    refine one_term m u v (mul_nonneg zero_le_two hc) (le_add_of_nonneg_right hp)
      (norm_nonneg _) (norm_nonneg _) (word_factor v ys 2 2 m (by omega) hm)
      (norm_word_L2_le_order m u xs (by omega)) ?_
    rw [mul_comm]
    exact le_add_of_nonneg_right (by positivity)
  refine (SobolevH1Product.componentProduct_L2_norm_le _ _ i).trans ?_
  exact one_term m u v hp (le_add_of_nonneg_left (mul_nonneg zero_le_two hc))
    (norm_nonneg _) (norm_nonneg _)
    (word_factor u xs 1 (xs.length-1+2) m (by omega) (by omega))
    (word_factor v ys 1 (ys.length-1+2) m (by omega) (by omega))
    (sharing u v (by omega))

theorem product_word (m : ℕ) (hm : 2 ≤ m) (u v : SmoothVector) (i : Fin 2)
    (js : List (Fin 2)) (hj : js.length ≤ m) :
    ‖vectorL2 (vectorDerivativeWord (componentProduct u v i) js)‖ ≤
      (2 : ℝ)^m * (tensorCost m * mixed m u v) := by
  have hcard : ((wordSplits js).length : ℝ) ≤ (2 : ℝ)^m := by
    rw [wordSplits_length]
    exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) hj
  rw [derivativeWord_componentProduct_expansion]
  exact (norm_list_sum_le_length _ _ _ (fun lr hlr =>
    term_bound m hm u v i lr.1 lr.2 ((wordSplits_lengths js lr hlr).le.trans hj))).trans
    (mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (tensorCost_nonneg m) (mixed_nonneg m u v)))

end SingleControl.PeriodicQuantitative
