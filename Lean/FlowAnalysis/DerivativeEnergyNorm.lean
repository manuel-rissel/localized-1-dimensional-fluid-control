module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.HigherEnergyForcing
public import FlowAnalysis.RealSmoothSobolev

@[expose] public section

/-!
# A genuine derivative-energy norm for physical splitting estimates

The finite family of actual spatial derivatives is placed in its Hilbert
product. Its scaled norm squares to the energy envelope already used by the
proved physical energy inequalities. The triangle inequality holds with
constant one. Equivalence with the Fourier Sobolev norm is used only for a
final endpoint conversion, not at each splitting step.
-/

noncomputable section

namespace FlowAnalysis.DerivativeEnergyNorm

open TorusFourier TorusSobolev FourierSobolevEnergy PeriodicSobolev
open BoundedDerivative HigherEnergyEvolution HigherEnergyForcing
open RealSmoothSobolev SobolevDerivativeBounds

/-- The actual finite derivative family in its Hilbert product. -/
def derivativeBundle (m : ℕ) : Sobolev (m : ℝ) →L[ℝ]
    PiLp 2 (fun _ : MultiIndex m => TorusL2) where
  toFun u := WithLp.toLp 2 (fun a => multiDerivative m a u)
  map_add' u v := by
    apply PiLp.ext
    intro a
    exact map_add (multiDerivative m a) u v
  map_smul' c u := by
    apply PiLp.ext
    intro a
    exact ((multiDerivative m a).restrictScalars ℝ).map_smul c u
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi (fun a => (multiDerivative m a).continuous))

@[simp] theorem derivativeBundle_apply (m : ℕ) (u : Sobolev (m : ℝ)) (a : MultiIndex m) :
    derivativeBundle m u a = multiDerivative m a u := rfl

/-- The fixed norm used throughout a splitting recurrence. -/
def energyNorm (m : ℕ) (u : Sobolev (m : ℝ)) : ℝ :=
  Real.sqrt (energyScale m) * ‖derivativeBundle m u‖

theorem energyNorm_nonneg (m : ℕ) (u : Sobolev (m : ℝ)) : 0 ≤ energyNorm m u :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

@[simp] theorem energyNorm_zero (m : ℕ) : energyNorm m 0 = 0 := by
  simp [energyNorm]

theorem energyNorm_add_le (m : ℕ) (u v : Sobolev (m : ℝ)) :
    energyNorm m (u + v) ≤ energyNorm m u + energyNorm m v := by
  unfold energyNorm
  rw [map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem energyNorm_smul (m : ℕ) (c : ℝ) (u : Sobolev (m : ℝ)) :
    energyNorm m (c • u) = |c| * energyNorm m u := by
  simp only [energyNorm, map_smul, norm_smul, Real.norm_eq_abs]
  ring

theorem energyNorm_neg (m : ℕ) (u : Sobolev (m : ℝ)) :
    energyNorm m (-u) = energyNorm m u := by simp [energyNorm]

theorem energyNorm_sub_rev (m : ℕ) (u v : Sobolev (m : ℝ)) :
    energyNorm m (u - v) = energyNorm m (v - u) := by
  rw [← neg_sub u v, energyNorm_neg]

theorem energyNorm_continuous (m : ℕ) : Continuous (energyNorm m) :=
  continuous_const.mul (derivativeBundle m).continuous.norm

theorem energyNorm_sq (m : ℕ) (u : Sobolev (m : ℝ)) :
    energyNorm m u ^ 2 = energyScale m * ∑ a : MultiIndex m, ‖multiDerivative m a u‖ ^ 2 := by
  rw [energyNorm, mul_pow, Real.sq_sqrt (energyScale_nonneg m), PiLp.norm_sq_eq_of_L2]
  rfl

/-- Exact identification with the already proved physical energy envelope. -/
theorem energyNorm_realize_sq (m : ℕ) (v : SmoothField) :
    energyNorm m (realize m v) ^ 2 = energyEnvelope m v (smooth v) (periodic v) := by
  rw [energyNorm_sq]
  change energyScale m * _ = energyScale m * _
  apply congrArg (fun z : ℝ => energyScale m * z)
  apply Finset.sum_congr rfl
  intro a _
  rw [realize_apply, multiDerivative_planarSobolev]

theorem norm_realize_le_energyNorm (m : ℕ) (v : SmoothField) :
    ‖realize m v‖ ≤ energyNorm m (realize m v) := by
  have h := energyEnvelope_controls_norm m v (smooth v) (periodic v)
  rw [← energyNorm_realize_sq] at h
  exact (sq_le_sq₀ (norm_nonneg _) (energyNorm_nonneg m _)).mp h

/-- The fixed equivalence constant depends only on the Sobolev order. -/
def comparisonConstant (m : ℕ) : ℝ :=
  Real.sqrt (energyScale m * derivativeEnergyConstant m)

theorem comparisonConstant_nonneg (m : ℕ) : 0 ≤ comparisonConstant m := Real.sqrt_nonneg _

theorem comparisonConstant_sq (m : ℕ) :
    comparisonConstant m ^ 2 = energyScale m * derivativeEnergyConstant m :=
  Real.sq_sqrt (mul_nonneg (energyScale_nonneg m) (derivativeEnergyConstant_nonneg m))

/-- This upper comparison is valid for every genuine Fourier Sobolev element,
without needing a smooth representative. -/
theorem energyNorm_le (m : ℕ) (u : Sobolev (m : ℝ)) :
    energyNorm m u ≤ comparisonConstant m * ‖u‖ := by
  have hsum : (∑ a : MultiIndex m, ‖multiDerivative m a u‖ ^ 2) ≤
      derivativeEnergyConstant m * ‖u‖ ^ 2 := by
    calc
      _ ≤ ∑ _a : MultiIndex m, ((2 * Real.pi) ^ m * ‖u‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro a _
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (multiDerivative_norm_le_order m a u)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, derivativeEnergyConstant]
        rw [mul_pow, ← pow_mul, Nat.mul_comm m 2]
        ring
  have hs := mul_le_mul_of_nonneg_left hsum (energyScale_nonneg m)
  rw [← energyNorm_sq] at hs
  apply (sq_le_sq₀ (energyNorm_nonneg m u)
    (mul_nonneg (comparisonConstant_nonneg m) (norm_nonneg u))).mp
  simpa only [mul_pow, comparisonConstant_sq, mul_assoc] using hs

end FlowAnalysis.DerivativeEnergyNorm
