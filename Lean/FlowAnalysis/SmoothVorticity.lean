module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.VorticityHodge
public import FlowAnalysis.SmoothHelmholtz

@[expose] public section

/-!
# Actual smooth curl and Biot--Savart, identified with the bounded operators

The spatial operators in this file are first defined by genuine quotient
coordinate derivatives and the already constructed inverse negative Laplacian.
Their Fourier symbols then prove equality with the Sobolev operators.
-/

noncomputable section

namespace FlowAnalysis.SmoothVorticity

open MeasureTheory FourierLeray TorusFourier TorusSobolev SobolevScale SobolevSymbol
open TorusSmooth TorusDerivatives TorusLaplacian TorusSolenoidal SmoothSobolev
open PeriodicInverseLaplacian VorticityFourier VorticityHodge

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The actual scalar curl, using genuine spatial differentiation. -/
def curlScalar (u : SmoothVector) : SmoothScalar :=
  TorusSmooth.sub (derivative (u 1) 0) (derivative (u 0) 1)

/-- A genuine scalar function encoded in the first component. -/
def encodeScalar (f : SmoothScalar) : SmoothVector := ![f, constantScalar 0]

/-- The actual smooth curl encoded in the first component. -/
def curlSmooth (u : SmoothVector) : SmoothVector := encodeScalar (curlScalar u)

/-- The actual smooth Biot--Savart velocity `(∂₂,-∂₁)(-Δ)⁻¹ u₁`. -/
def biotSmooth (u : SmoothVector) : SmoothVector :=
  ![derivative (inverseLaplacian (u 0)) 1,
    TorusSmooth.neg (derivative (inverseLaplacian (u 0)) 0)]

theorem curlScalar_fourier (u : SmoothVector) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (curlScalar u).val k =
      symbol k 0 * fourier (vectorL2 u) k 1 -
        symbol k 1 * fourier (vectorL2 u) k 0 := by
  rw [curlScalar, sub_val, mFourierCoeff_sub, mFourierCoeff_derivative,
    mFourierCoeff_derivative, vectorL2_fourier_component, vectorL2_fourier_component]

theorem curlScalar_mean_zero (u : SmoothVector) : scalarMean (curlScalar u) = 0 := by
  rw [scalarMean_eq_fourier_zero, curlScalar_fourier]
  simp

theorem encodeScalar_fourier (f : SmoothScalar) (k : Frequency) :
    fourier (vectorL2 (encodeScalar f)) k =
      pair (UnitAddTorus.mFourierCoeff f.val k) 0 := by
  ext i
  fin_cases i
  · rw [vectorL2_fourier_component]
    rfl
  · rw [vectorL2_fourier_component]
    change UnitAddTorus.mFourierCoeff (constantScalar 0).val k = 0
    rw [constantScalar_fourier]
    split_ifs <;> rfl

theorem curlSmooth_fourier (u : SmoothVector) (k : Frequency) :
    fourier (vectorL2 (curlSmooth u)) k = curlMultiplier k (fourier (vectorL2 u) k) := by
  rw [curlSmooth, encodeScalar_fourier, curlScalar_fourier]
  rfl

theorem biotSmooth_fourier (u : SmoothVector) (k : Frequency) :
    fourier (vectorL2 (biotSmooth u)) k = biotMultiplier k (fourier (vectorL2 u) k) := by
  ext i
  fin_cases i
  · rw [vectorL2_fourier_component]
    change UnitAddTorus.mFourierCoeff (derivative (inverseLaplacian (u 0)) 1).val k =
      symbol k 1 * inverseSymbol k * fourier (vectorL2 u) k 0
    rw [mFourierCoeff_derivative, inverseLaplacian_fourier, vectorL2_fourier_component]
    ring
  · rw [vectorL2_fourier_component]
    change UnitAddTorus.mFourierCoeff (-(derivative (inverseLaplacian (u 0)) 0).val) k =
      -(symbol k 0 * inverseSymbol k * fourier (vectorL2 u) k 0)
    rw [mFourierCoeff_neg, mFourierCoeff_derivative, inverseLaplacian_fourier,
      vectorL2_fourier_component]
    ring

theorem biotSmooth_hasZeroDivergence (u : SmoothVector) :
    HasZeroDivergence (biotSmooth u) := by
  apply hasZeroDivergence_of_frequencyDivergence_zero
  intro k
  rw [biotSmooth_fourier]
  exact biotMultiplier_divergence k _

theorem biotSmooth_mean_zero (u : SmoothVector) : mean (vectorL2 (biotSmooth u)) = 0 := by
  rw [← fourier_zero_eq_mean, biotSmooth_fourier, biotMultiplier_zero_frequency]

theorem curlSmooth_mean_zero (u : SmoothVector) : mean (vectorL2 (curlSmooth u)) = 0 := by
  rw [← fourier_zero_eq_mean, curlSmooth_fourier, curlMultiplier_zero_frequency]

/-- Integer-order notation without coercion transports in applications. -/
def curlNat (m : ℕ) : Sobolev ((m + 1 : ℕ) : ℝ) →L[ℂ] Sobolev (m : ℝ) :=
  operator (C := 4 * Real.pi) (Nat.cast_nonneg m) curlMultiplier (by positivity)
    (by simpa only [Nat.cast_add, Nat.cast_one] using curl_estimate (m : ℝ))

def biotNat (m : ℕ) : Sobolev (m : ℝ) →L[ℂ] Sobolev ((m + 1 : ℕ) : ℝ) :=
  operator (C := 2) (Nat.cast_nonneg (m + 1)) biotMultiplier (by norm_num)
    (by simpa only [Nat.cast_add, Nat.cast_one] using biot_estimate (m : ℝ))

theorem curlNat_fourier (m : ℕ) (u : Sobolev ((m + 1 : ℕ) : ℝ)) (k : Frequency) :
    fourier (curlNat m u).1 k = curlMultiplier k (fourier u.1 k) :=
  operator_fourier _ _ _ _ _ _

theorem biotNat_fourier (m : ℕ) (w : Sobolev (m : ℝ)) (k : Frequency) :
    fourier (biotNat m w).1 k = biotMultiplier k (fourier w.1 k) :=
  operator_fourier _ _ _ _ _ _

theorem curlNat_norm_le (m : ℕ) (u : Sobolev ((m + 1 : ℕ) : ℝ)) :
    ‖curlNat m u‖ ≤ (4 * Real.pi) * ‖u‖ :=
  operator_norm_le _ _ _ _ _

theorem biotNat_norm_le (m : ℕ) (w : Sobolev (m : ℝ)) :
    ‖biotNat m w‖ ≤ 2 * ‖w‖ :=
  operator_norm_le _ _ _ _ _

/-- The bounded operator is exactly the independently defined spatial curl. -/
theorem curl_ofSmoothVector (m : ℕ) (u : SmoothVector) :
    curlNat m (ofSmoothVector (m + 1) u) = ofSmoothVector m (curlSmooth u) := by
  apply eq_of_fourier_eq
  intro k
  rw [curlNat_fourier, ofSmoothVector_underlying, ofSmoothVector_underlying,
    curlSmooth_fourier]

/-- The bounded, one-order smoothing operator is exactly the independently
constructed smooth inverse-curl velocity. -/
theorem biot_ofSmoothVector (m : ℕ) (u : SmoothVector) :
    biotNat m (ofSmoothVector m u) = ofSmoothVector (m + 1) (biotSmooth u) := by
  apply eq_of_fourier_eq
  intro k
  rw [biotNat_fourier, ofSmoothVector_underlying, ofSmoothVector_underlying,
    biotSmooth_fourier]

theorem curlSmooth_norm_le (m : ℕ) (u : SmoothVector) :
    ‖ofSmoothVector m (curlSmooth u)‖ ≤ (4 * Real.pi) * ‖ofSmoothVector (m + 1) u‖ := by
  rw [← curl_ofSmoothVector]
  exact curlNat_norm_le m _

theorem biotSmooth_norm_le (m : ℕ) (u : SmoothVector) :
    ‖ofSmoothVector (m + 1) (biotSmooth u)‖ ≤ 2 * ‖ofSmoothVector m u‖ := by
  rw [← biot_ofSmoothVector]
  exact biotNat_norm_le m _

/-- The inverse Laplacian definition has the correct sign: actual curl of
the velocity recovers the scalar input after removing its mean. -/
theorem curlScalar_biotSmooth (u : SmoothVector) :
    curlScalar (biotSmooth u) =
      TorusSmooth.sub (u 0) (constantScalar (scalarMean (u 0))) := by
  apply smoothScalar_eq_of_fourier_eq
  intro k
  have h := congrArg (fun z : Coefficient => z 0)
    (curlMultiplier_biotMultiplier k (fourier (vectorL2 u) k))
  rw [← biotSmooth_fourier, ← curlSmooth_fourier, curlSmooth,
    encodeScalar_fourier] at h
  change UnitAddTorus.mFourierCoeff (curlScalar (biotSmooth u)).val k =
    if k = 0 then 0 else fourier (vectorL2 u) k 0 at h
  rw [sub_val, mFourierCoeff_sub, constantScalar_fourier]
  by_cases hk : k = 0
  · subst k
    simpa [scalarMean_eq_fourier_zero] using h
  · simpa only [ite_eq_right hk, vectorL2_fourier_component, sub_zero] using h

end FlowAnalysis.SmoothVorticity
