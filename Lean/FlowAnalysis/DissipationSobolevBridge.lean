module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.StokesDerivativeEnergy
public import FlowAnalysis.SobolevProductEstimates
public import FlowAnalysis.SobolevDerivativeBounds

@[expose] public section

/-!
# One higher Sobolev order from genuine viscous dissipation

The differentiated viscous energy contains both pure derivatives of the next
order. The Fourier Sobolev norm is therefore bounded by the current derivative
energy plus its actual dissipative term. The zeroth derivative is retained,
so this estimate is valid with arbitrary spatial mean.
-/

noncomputable section

namespace FlowAnalysis.DissipationSobolevBridge

open FourierLeray TorusFourier TorusSobolev TorusSmooth TorusDerivatives SmoothSobolev
open PhysicalEnergy DerivativeEnergyCancellation StokesDerivativeEnergy
open PeriodicSobolev FourierSobolevEnergy SobolevProductEstimates SobolevDerivativeBounds

/-- The last coordinate derivative of a pure derivative word is its next
pure derivative, as an equality of the genuine L2 fields. -/
theorem coordinate_pure_word (m : ℕ) (u : SmoothVector) (j : Fin 2) :
    coordinateL2 (vectorDerivativeWord u (List.replicate m j)) j =
      vectorL2 (vectorDerivativeWord u (List.replicate (m + 1) j)) := by
  apply fourier.injective
  apply lp.ext
  funext k
  rw [coordinateL2_fourier, vectorWord_fourier, vectorWord_fourier]
  simp only [List.map_replicate, List.prod_replicate, smul_smul, pow_succ']

theorem first_pure_sq_le_dissipation (m : ℕ) (u : SmoothVector) :
    ‖vectorL2 (vectorDerivativeWord u (List.replicate (m + 1) 0))‖ ^ 2 ≤
      derivativeDissipation m u := by
  have hs := Finset.single_le_sum
    (f := fun a : MultiIndex m =>
      ‖coordinateL2 (vectorDerivativeWord u (coordinateIndices m a)) 0‖ ^ 2 +
        ‖coordinateL2 (vectorDerivativeWord u (coordinateIndices m a)) 1‖ ^ 2)
    (fun a (_ : a ∈ Finset.univ) => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.mem_univ (firstIndex m))
  have h₁ : ‖coordinateL2 (vectorDerivativeWord u (coordinateIndices m (firstIndex m))) 0‖ ^ 2 ≤
      derivativeDissipation m u := (le_add_of_nonneg_right (sq_nonneg _)).trans hs
  simpa only [coordinateIndices, firstIndex, List.replicate_zero, List.append_nil,
    coordinate_pure_word] using h₁

theorem second_pure_sq_le_dissipation (m : ℕ) (u : SmoothVector) :
    ‖vectorL2 (vectorDerivativeWord u (List.replicate (m + 1) 1))‖ ^ 2 ≤
      derivativeDissipation m u := by
  have hs := Finset.single_le_sum
    (f := fun a : MultiIndex m =>
      ‖coordinateL2 (vectorDerivativeWord u (coordinateIndices m a)) 0‖ ^ 2 +
        ‖coordinateL2 (vectorDerivativeWord u (coordinateIndices m a)) 1‖ ^ 2)
    (fun a (_ : a ∈ Finset.univ) => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.mem_univ (secondIndex m))
  have h₁ : ‖coordinateL2 (vectorDerivativeWord u (coordinateIndices m (secondIndex m))) 1‖ ^ 2 ≤
      derivativeDissipation m u := (le_add_of_nonneg_left (sq_nonneg _)).trans hs
  simpa only [coordinateIndices, secondIndex, List.replicate_zero, List.nil_append,
    coordinate_pure_word] using h₁

def coercivityConstant (m : ℕ) : ℝ := 2 * (3 : ℝ) ^ (m + 1)

theorem coercivityConstant_pos (m : ℕ) : 0 < coercivityConstant m := by
  unfold coercivityConstant
  positivity

/-- The actual order-(m+1) norm is controlled, without a mean-zero hypothesis. -/
theorem next_norm_sq_le (m : ℕ) (u : SmoothVector) :
    ‖ofSmoothVector (m + 1) u‖ ^ 2 ≤ coercivityConstant m *
      (derivativeEnergy m (derivativeField m u) + derivativeDissipation m u) := by
  have h₀ : ‖vectorL2 u‖ ^ 2 ≤ derivativeEnergy m (derivativeField m u) := by
    simpa only [derivativeField_zero] using
      norm_sq_le_derivativeEnergy m (derivativeField m u) (zeroIndex m)
  have h₁ := first_pure_sq_le_dissipation m u
  have h₂ := second_pure_sq_le_dissipation m u
  calc
    _ ≤ (3 : ℝ) ^ (m + 1) * (‖vectorL2 u‖ ^ 2 +
        ‖vectorL2 (vectorDerivativeWord u (List.replicate (m + 1) 0))‖ ^ 2 +
        ‖vectorL2 (vectorDerivativeWord u (List.replicate (m + 1) 1))‖ ^ 2) :=
      norm_sq_le_three_derivatives (m + 1) u
    _ ≤ (3 : ℝ) ^ (m + 1) *
        (derivativeEnergy m (derivativeField m u) +
          derivativeDissipation m u + derivativeDissipation m u) := by gcongr
    _ ≤ _ := by
      unfold coercivityConstant
      have hE := derivativeEnergy_nonneg m (derivativeField m u)
      have hc : 0 ≤ (3 : ℝ) ^ (m + 1) := by positivity
      nlinarith

end FlowAnalysis.DissipationSobolevBridge
