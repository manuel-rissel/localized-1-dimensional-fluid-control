module
public import SingleControl.PeriodicQuantitativeProductTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The tame product estimate and its application to physical transport -/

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

open PhysicalTranslatedControl (transportField)

def constant (m : ℕ) := (3:ℝ)^(m+1) * (2:ℝ)^m * tensorCost m

theorem constant_nonneg (m : ℕ) : 0 ≤ constant m :=
  mul_nonneg (by positivity) (tensorCost_nonneg m)

theorem row_bound (m : ℕ) (hm : 2 ≤ m) (u v : SmoothVector) (i : Fin 2) :
    ‖ofSmoothVector m (componentProduct u v i)‖ ≤ constant m * mixed m u v := by
  let D := (2:ℝ)^m * (tensorCost m * mixed m u v)
  have hD : 0 ≤ D := mul_nonneg (by positivity)
    (mul_nonneg (tensorCost_nonneg _) (mixed_nonneg _ _ _))
  have hb : ‖vectorL2 (componentProduct u v i)‖ ≤ D := by
    have he : vectorDerivativeWord (componentProduct u v i) [] = componentProduct u v i := by
      ext j q
      rfl
    simpa only [he] using product_word m hm u v i [] (by simp)
  have hj (j : Fin 2) :
      ‖vectorL2 (vectorDerivativeWord (componentProduct u v i) (List.replicate m j))‖ ≤ D :=
    product_word m hm u v i _ (by simp only [List.length_replicate,le_refl])
  have h := SobolevBackgroundProduct.norm_le_of_three_derivative_bounds m
    (componentProduct u v i) hD hb (hj 0) (hj 1)
  refine h.trans (le_of_eq ?_)
  unfold D constant
  ring

/-- The Hilbert norm obtained by summing the squared Hᵐ norms of the
two rows of the genuine tensor product. -/
def tensor (m : ℕ) (u v : SmoothVector) := Real.sqrt
  (∑ i : Fin 2, ‖ofSmoothVector m (componentProduct u v i)‖ ^ 2)

/-- The high derivative may occur on either factor. The low norm always
uses exactly two derivatives, independently of m. -/
theorem product (m : ℕ) (hm : 2 ≤ m) (u v : SmoothVector) :
    tensor m u v ≤ (2 * constant m) *
      (‖ofSmoothVector m u‖ * ‖ofSmoothVector 2 v‖ +
       ‖ofSmoothVector 2 u‖ * ‖ofSmoothVector m v‖) := by
  have he := mul_nonneg (constant_nonneg m) (mixed_nonneg m u v)
  unfold tensor
  change _ ≤ 2 * constant m * mixed m u v
  rw [mul_assoc,Fin.sum_univ_two]
  apply Real.sqrt_le_iff.mpr
  exact ⟨mul_nonneg zero_le_two he,by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (row_bound m hm u v 0) 2,
      pow_le_pow_left₀ (norm_nonneg _) (row_bound m hm u v 1) 2,
      sq_nonneg (constant m * mixed m u v)]⟩

private theorem transport_word (m : ℕ) (hm : 2 ≤ m) (u v : SmoothVector)
    (js : List (Fin 2)) (hj : js.length + 1 ≤ m) :
    ‖vectorL2 (vectorDerivativeWord (quotientTransport u v) js)‖ ≤
      2 * ((2:ℝ)^m * (tensorCost m * mixed m u v)) := by
  have hcard : ((wordSplits js).length : ℝ) ≤ (2:ℝ)^m := by
    rw [wordSplits_length]
    exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (by omega : js.length ≤ m)
  have hi (i : Fin 2) :
      ‖vectorL2 (vectorDerivativeWord (componentProduct u (vectorDerivativeWord v [i]) i) js)‖ ≤
        (2:ℝ)^m * (tensorCost m * mixed m u v) := by
    rw [derivativeWord_componentProduct_expansion]
    refine (norm_list_sum_le_length _ _ _ (fun lr hlr => ?_)).trans
      (mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (tensorCost_nonneg _) (mixed_nonneg m u v)))
    have he := wordSplits_lengths js lr hlr
    have hh := term_bound m hm u v i lr.1 (i :: lr.2) (by simp only [List.length_cons]; omega)
    rwa [vectorDerivativeWord_cons] at hh
  rw [quotientTransport, vectorDerivativeWord_add, vectorL2_add,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hi 0) (hi 1))

theorem transport (m : ℕ) (hm : 2 ≤ m) (u v : SmoothField) :
    ‖realize (m-1) (transportField u v)‖ ≤
      (2 * constant m) * (‖realize m u‖ * ‖realize 2 v‖ +
        ‖realize 2 u‖ * ‖realize m v‖) := by
  change ‖ofSmoothVector (m-1) (ofPeriodicPlanar (PhysicalStress.transport u v)
    (transport_contDiff (smooth u) (smooth v)) (transport_periodic (periodic u) (periodic v)))‖ ≤ _
  rw [ofPeriodicPlanar_transport u v (smooth _) (smooth _) (periodic _) (periodic _)]
  let U := ofPeriodicPlanar u (smooth u) (periodic u)
  let V := ofPeriodicPlanar v (smooth v) (periodic v)
  let D := 2 * ((2:ℝ)^m * (tensorCost m * mixed m U V))
  have hD : 0 ≤ D := mul_nonneg zero_le_two (mul_nonneg (by positivity)
    (mul_nonneg (tensorCost_nonneg _) (mixed_nonneg _ _ _)))
  have hb : ‖vectorL2 (quotientTransport U V)‖ ≤ D := by
    have he : vectorDerivativeWord (quotientTransport U V) [] = quotientTransport U V := by
      ext i q
      rfl
    simpa only [he] using transport_word m hm U V [] (by simp; omega)
  have hj (j : Fin 2) :
      ‖vectorL2 (vectorDerivativeWord (quotientTransport U V) (List.replicate (m - 1) j))‖ ≤ D :=
    transport_word m hm U V _ (by simp only [List.length_replicate]; omega)
  have h := SobolevBackgroundProduct.norm_le_of_three_derivative_bounds (m - 1)
    (quotientTransport U V) hD hb (hj 0) (hj 1)
  refine h.trans ?_
  change _ ≤ (2 * constant m) * mixed m U V
  unfold constant D
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
    (show m-1+1 ≤ m+1 by omega)
  exact (mul_le_mul_of_nonneg_right he hD).trans (le_of_eq (by unfold D; ring))

end SingleControl.PeriodicQuantitative
