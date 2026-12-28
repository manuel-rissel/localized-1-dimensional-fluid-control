module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevScale

@[expose] public section

/-!
# Bounded Fourier matrix multipliers between actual Sobolev spaces

The output is an actual torus L² field with the prescribed weighted Fourier
coefficients, constructed using the proved surjective weighted isometry.
Every loss or gain of order appears in a pointwise weighted estimate.
-/

noncomputable section

namespace FlowAnalysis.SobolevSymbol

open FourierLeray TorusFourier TorusSobolev SobolevScale
open scoped ENNReal

/-- The genuine weighted Fourier transform, including its constructed inverse. -/
def weightedEquiv (s : ℝ) (hs : 0 ≤ s) : Sobolev s ≃ₗᵢ[ℂ] FourierL2 :=
  LinearIsometryEquiv.ofSurjective (weightedIsometry s) (weighted_surjective hs)

@[simp] theorem weightedEquiv_apply (s : ℝ) (hs : 0 ≤ s) (u : Sobolev s) :
    weightedEquiv s hs u = weighted s u := rfl

@[simp] theorem weightedEquiv_symm_weighted (s : ℝ) (hs : 0 ≤ s) (u : FourierL2) :
    weighted s ((weightedEquiv s hs).symm u) = u :=
  (weightedEquiv s hs).apply_symm_apply u

/-- A coefficient symbol together with the precise order-sensitive estimate. -/
def Estimate (s t C : ℝ) (A : Frequency → Coefficient →ₗ[ℂ] Coefficient) : Prop :=
  ∀ k v, sobolevWeight t k * ‖A k v‖ ≤ C * (sobolevWeight s k * ‖v‖)

/-- The conjugated symbol acting on the norm-defining weighted coefficients. -/
def normalized (s t : ℝ) (A : Frequency → Coefficient →ₗ[ℂ] Coefficient)
    (k : Frequency) : Coefficient →ₗ[ℂ] Coefficient :=
  ((sobolevWeight t k / sobolevWeight s k : ℝ) : ℂ) • A k

theorem normalized_norm_le {s t C : ℝ}
    (A : Frequency → Coefficient →ₗ[ℂ] Coefficient) (hA : Estimate s t C A)
    (k : Frequency) (v : Coefficient) :
    ‖normalized s t A k v‖ ≤ C * ‖v‖ := by
  change ‖((sobolevWeight t k / sobolevWeight s k : ℝ) : ℂ) • A k v‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (sobolevWeight_pos t k) (sobolevWeight_pos s k))]
  rw [div_mul_eq_mul_div, div_le_iff₀ (sobolevWeight_pos s k)]
  nlinarith [hA k v]

theorem normalized_memℓp {s t C : ℝ}
    (A : Frequency → Coefficient →ₗ[ℂ] Coefficient) (hC : 0 ≤ C)
    (hA : Estimate s t C A) (u : FourierL2) :
    Memℓp (fun k => normalized s t A k (u k)) (2 : ENNReal) := by
  apply memℓp_gen
  apply Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k => ?_) ((lp.memℓp (C • u)).summable (by norm_num))
  apply Real.rpow_le_rpow (norm_nonneg _)
  · simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hC] using normalized_norm_le A hA k (u k)
  · norm_num

def normalizedL2 {s t C : ℝ}
    (A : Frequency → Coefficient →ₗ[ℂ] Coefficient) (hC : 0 ≤ C)
    (hA : Estimate s t C A) (u : FourierL2) : FourierL2 :=
  ⟨fun k => normalized s t A k (u k), normalized_memℓp A hC hA u⟩

theorem normalizedL2_norm_le {s t C : ℝ}
    (A : Frequency → Coefficient →ₗ[ℂ] Coefficient) (hC : 0 ≤ C)
    (hA : Estimate s t C A) (u : FourierL2) :
    ‖normalizedL2 A hC hA u‖ ≤ C * ‖u‖ := by
  calc
    _ ≤ ‖C • u‖ := by
      apply fourierL2_norm_le
      intro k
      simpa only [normalizedL2, lp.coeFn_smul, Pi.smul_apply,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using
        normalized_norm_le A hA k (u k)
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]

def normalizedOperator {s t C : ℝ}
    (A : Frequency → Coefficient →ₗ[ℂ] Coefficient) (hC : 0 ≤ C)
    (hA : Estimate s t C A) : FourierL2 →L[ℂ] FourierL2 :=
  LinearMap.mkContinuous
    { toFun := normalizedL2 A hC hA
      map_add' := by
        intro u v
        apply lp.ext
        funext k
        exact (normalized s t A k).map_add (u k) (v k)
      map_smul' := by
        intro c u
        apply lp.ext
        funext k
        exact (normalized s t A k).map_smul c (u k) }
    C (normalizedL2_norm_le A hC hA)

/-- A bounded multiplier on actual functions. Only nonnegative output order
is needed to reconstruct an actual L² field. -/
def operator {s t C : ℝ} (ht : 0 ≤ t)
    (A : Frequency → Coefficient →ₗ[ℂ] Coefficient) (hC : 0 ≤ C)
    (hA : Estimate s t C A) : Sobolev s →L[ℂ] Sobolev t :=
  (weightedEquiv t ht).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((normalizedOperator A hC hA).comp (weightedIsometry s).toContinuousLinearMap)

theorem operator_weighted {s t C : ℝ} (ht : 0 ≤ t)
    (A : Frequency → Coefficient →ₗ[ℂ] Coefficient) (hC : 0 ≤ C)
    (hA : Estimate s t C A) (u : Sobolev s) :
    weighted t (operator ht A hC hA u) = normalizedL2 A hC hA (weighted s u) :=
  (weightedEquiv t ht).apply_symm_apply _

theorem operator_fourier {s t C : ℝ} (ht : 0 ≤ t)
    (A : Frequency → Coefficient →ₗ[ℂ] Coefficient) (hC : 0 ≤ C)
    (hA : Estimate s t C A) (u : Sobolev s) (k : Frequency) :
    fourier (operator ht A hC hA u).1 k = A k (fourier u.1 k) := by
  have h := congrArg (fun v : FourierL2 => v k) (operator_weighted ht A hC hA u)
  change (sobolevWeight t k : ℂ) • fourier (operator ht A hC hA u).1 k =
    ((sobolevWeight t k / sobolevWeight s k : ℝ) : ℂ) •
      (A k ((sobolevWeight s k : ℂ) • fourier u.1 k)) at h
  have hw : (sobolevWeight s k : ℂ) ≠ 0 := by
    exact_mod_cast (sobolevWeight_pos s k).ne'
  rw [map_smul, smul_smul, Complex.ofReal_div, div_mul_cancel₀ _ hw] at h
  have ht' : (sobolevWeight t k : ℂ) ≠ 0 := by
    exact_mod_cast (sobolevWeight_pos t k).ne'
  have hh := congrArg (fun z : Coefficient => (sobolevWeight t k : ℂ)⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ ht', one_smul] using hh

theorem operator_norm_le {s t C : ℝ} (ht : 0 ≤ t)
    (A : Frequency → Coefficient →ₗ[ℂ] Coefficient) (hC : 0 ≤ C)
    (hA : Estimate s t C A) (u : Sobolev s) :
    ‖operator ht A hC hA u‖ ≤ C * ‖u‖ := by
  rw [norm_eq_weighted, operator_weighted]
  exact normalizedL2_norm_le A hC hA (weighted s u)

theorem operator_opNorm_le {s t C : ℝ} (ht : 0 ≤ t)
    (A : Frequency → Coefficient →ₗ[ℂ] Coefficient) (hC : 0 ≤ C)
    (hA : Estimate s t C A) : ‖operator ht A hC hA‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (operator_norm_le ht A hC hA)

/-- Actual functions are uniquely determined by all their vector coefficients. -/
theorem eq_of_fourier_eq {s : ℝ} (u v : Sobolev s)
    (h : ∀ k, fourier u.1 k = fourier v.1 k) : u = v := by
  apply Subtype.ext
  apply fourier.injective
  apply lp.ext
  exact funext h

end FlowAnalysis.SobolevSymbol
