module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusFourier

@[expose] public section

/-!
# Fourier Sobolev norms on actual torus functions

This file puts the weighted Fourier norm on the subspace of the genuine
torus L² space whose weighted integral coefficients are square summable.
In particular the norm is not the inherited L² norm of that subspace.
It constructs the induced normed complex vector space, proves the actual
Leray projection is a contraction for this norm, and bounds the genuine
spatial mean by the norm.  For nonnegative order, the inclusion in L² is
also a contraction.

For negative order this is only the intersection of the usual negative
Sobolev space with L², not its distributional completion.  No equivalence
with norms of physical derivatives is asserted.  On the unit torus the
chosen equivalent Sobolev weight is `(1 + |k|²)^(s/2)`.
-/

noncomputable section

namespace FlowAnalysis
namespace TorusSobolev

open FourierLeray TorusFourier
open scoped ENNReal

def HasOrder (s : ℝ) (u : TorusL2) : Prop :=
  Memℓp (fun k => (sobolevWeight s k : ℂ) • fourier u k) (2 : ENNReal)

theorem hasOrder_zero (s : ℝ) : HasOrder s (0 : TorusL2) := by
  simpa [HasOrder, Pi.zero_def] using (zero_memℓp : Memℓp (0 : Frequency → Coefficient) (2 : ENNReal))

theorem HasOrder.add {s : ℝ} {u v : TorusL2} (hu : HasOrder s u) (hv : HasOrder s v) :
    HasOrder s (u + v) := by
  simpa [HasOrder, map_add, smul_add, Pi.add_def] using Memℓp.add hu hv

theorem HasOrder.smul {s : ℝ} {u : TorusL2} (hu : HasOrder s u) (c : ℂ) :
    HasOrder s (c • u) := by
  simpa only [HasOrder, map_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_def,
    smul_smul, mul_comm] using Memℓp.const_smul hu c

def subspace (s : ℝ) : Submodule ℂ TorusL2 where
  carrier := {u | HasOrder s u}
  zero_mem' := hasOrder_zero s
  add_mem' := HasOrder.add
  smul_mem' c _ hu := hu.smul c

/-- Actual torus functions, equipped below with their weighted Fourier norm. -/
def Sobolev (s : ℝ) : Type := subspace s

instance (s : ℝ) : AddCommGroup (Sobolev s) :=
  inferInstanceAs (AddCommGroup (subspace s))

instance (s : ℝ) : Module ℂ (Sobolev s) :=
  inferInstanceAs (Module ℂ (subspace s))

/-- The norm-defining weighted coefficients are the integral Fourier coefficients. -/
def weighted (s : ℝ) : Sobolev s →ₗ[ℂ] FourierL2 where
  toFun u := weightedCoefficients s (fourier u.1) u.2
  map_add' u v := by
    apply lp.ext
    funext k
    change (sobolevWeight s k : ℂ) • fourier (u.1 + v.1) k =
      (sobolevWeight s k : ℂ) • fourier u.1 k + (sobolevWeight s k : ℂ) • fourier v.1 k
    simp only [map_add, lp.coeFn_add, Pi.add_apply, smul_add]
  map_smul' c u := by
    apply lp.ext
    funext k
    change (sobolevWeight s k : ℂ) • fourier (c • u.1) k =
      c • ((sobolevWeight s k : ℂ) • fourier u.1 k)
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_smul, mul_comm]

@[simp] theorem weighted_apply (s : ℝ) (u : Sobolev s) (k : Frequency) :
    weighted s u k = (sobolevWeight s k : ℂ) • fourier u.1 k := rfl

theorem weighted_injective (s : ℝ) : Function.Injective (weighted s) := by
  intro u v h
  apply Subtype.ext
  apply fourier.injective
  apply lp.ext
  funext k
  have hk := congrArg (fun z : FourierL2 => z k) h
  change (sobolevWeight s k : ℂ) • fourier u.1 k =
    (sobolevWeight s k : ℂ) • fourier v.1 k at hk
  have hw : (sobolevWeight s k : ℂ) ≠ 0 := by
    exact_mod_cast (sobolevWeight_pos s k).ne'
  have hi := congrArg (fun z : Coefficient => (sobolevWeight s k : ℂ)⁻¹ • z) hk
  simpa only [smul_smul, inv_mul_cancel₀ hw, one_smul] using hi

instance (s : ℝ) : NormedAddCommGroup (Sobolev s) :=
  NormedAddCommGroup.induced (Sobolev s) FourierL2 (weighted s).toAddMonoidHom
    (weighted_injective s)

instance (s : ℝ) : NormedSpace ℂ (Sobolev s) :=
  NormedSpace.induced ℂ (Sobolev s) FourierL2 (weighted s)

theorem norm_eq_weighted (s : ℝ) (u : Sobolev s) : ‖u‖ = ‖weighted s u‖ := rfl

theorem norm_sq_eq_weighted_sum (s : ℝ) (u : Sobolev s) :
    ‖u‖ ^ 2 = ∑' k, ‖(sobolevWeight s k : ℂ) • fourier u.1 k‖ ^ 2 := by
  rw [norm_eq_weighted, FourierTranspose.norm_sq_eq_tsum]
  rfl

theorem leray_hasOrder {s : ℝ} {u : TorusL2} (hu : HasOrder s u) :
    HasOrder s (leray u) := by
  have h := weighted_multiplier_memℓp s (fourier u) hu
  simpa only [HasOrder, fourier_leray, lerayL2_apply] using h

def projectionLinear (s : ℝ) : Sobolev s →ₗ[ℂ] Sobolev s where
  toFun u := ⟨leray u.1, leray_hasOrder u.2⟩
  map_add' u v := by apply Subtype.ext; exact leray.map_add _ _
  map_smul' c u := by apply Subtype.ext; exact leray.map_smul _ _

theorem projection_weighted (s : ℝ) (u : Sobolev s) :
    weighted s (projectionLinear s u) = lerayL2 (weighted s u) := by
  apply lp.ext
  funext k
  change (sobolevWeight s k : ℂ) • fourier (leray u.1) k =
    multiplier k ((sobolevWeight s k : ℂ) • fourier u.1 k)
  rw [fourier_leray, lerayL2_apply, multiplier_commutes_weight]

theorem projection_norm_le (s : ℝ) (u : Sobolev s) :
    ‖projectionLinear s u‖ ≤ ‖u‖ := by
  rw [norm_eq_weighted, norm_eq_weighted, projection_weighted]
  exact lerayL2_norm_le _

/-- The actual Leray projection is bounded for the genuine weighted function norm. -/
def projection (s : ℝ) : Sobolev s →L[ℂ] Sobolev s :=
  (projectionLinear s).mkContinuous 1 (by intro u; simpa using projection_norm_le s u)

theorem projection_opNorm_le (s : ℝ) : ‖projection s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖projectionLinear s u‖ ≤ 1 * ‖u‖
  simpa using projection_norm_le s u

@[simp] theorem projection_underlying (s : ℝ) (u : Sobolev s) :
    (projection s u).1 = leray u.1 := rfl

theorem projection_idempotent (s : ℝ) (u : Sobolev s) :
    projection s (projection s u) = projection s u := by
  apply Subtype.ext
  exact leray_idempotent _

theorem projection_mean (s : ℝ) (u : Sobolev s) :
    mean (projection s u).1 = mean u.1 := leray_preserves_mean _

theorem sobolevWeight_zero (s : ℝ) : sobolevWeight s (0 : Frequency) = 1 := by
  simp [sobolevWeight, squaredFrequency]

/-- The mean is an actual torus integral and is controlled in every stated order. -/
theorem mean_norm_le (s : ℝ) (u : Sobolev s) : ‖mean u.1‖ ≤ ‖u‖ := by
  rw [norm_eq_weighted, ← fourier_zero_eq_mean]
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (weighted s u) 0
  simpa [weighted_apply, sobolevWeight_zero] using h

theorem one_le_sobolevWeight {s : ℝ} (hs : 0 ≤ s) (k : Frequency) :
    1 ≤ sobolevWeight s k := by
  apply Real.one_le_rpow
  · rw [← frequencyVector_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · exact div_nonneg hs (by norm_num)

theorem underlying_norm_le {s : ℝ} (hs : 0 ≤ s) (u : Sobolev s) :
    ‖u.1‖ ≤ ‖u‖ := by
  rw [← fourier.norm_map u.1, norm_eq_weighted]
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ENNReal).toReal)
    (norm_nonneg _)
  intro t
  calc
    ∑ k ∈ t, ‖fourier u.1 k‖ ^ (2 : ENNReal).toReal
      ≤ ∑ k ∈ t, ‖weighted s u k‖ ^ (2 : ENNReal).toReal := by
        apply Finset.sum_le_sum
        intro k hk
        apply Real.rpow_le_rpow (norm_nonneg _)
        · rw [weighted_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (sobolevWeight_pos s k)]
          exact le_mul_of_one_le_left (norm_nonneg _) (one_le_sobolevWeight hs k)
        · norm_num
    _ ≤ ‖weighted s u‖ ^ (2 : ENNReal).toReal :=
      lp.sum_rpow_le_norm_rpow (by norm_num) (weighted s u) t

/-- The inclusion of nonnegative-order states into the actual L² space is bounded. -/
def inclusion (s : ℝ) (hs : 0 ≤ s) : Sobolev s →L[ℂ] TorusL2 :=
  LinearMap.mkContinuous
    { toFun := fun u => u.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (by
      intro u
      change ‖u.1‖ ≤ 1 * ‖u‖
      simpa using underlying_norm_le hs u)

/-- At nonnegative order, division by the weight is bounded on actual ℓ². -/
theorem inverseWeight_memℓp {s : ℝ} (hs : 0 ≤ s) (u : FourierL2) :
    Memℓp (fun k => (sobolevWeight s k : ℂ)⁻¹ • u k) (2 : ENNReal) := by
  apply memℓp_gen
  apply Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k => ?_) ((lp.memℓp u).summable (by norm_num))
  apply Real.rpow_le_rpow (norm_nonneg _)
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sobolevWeight_pos s k)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_sobolevWeight hs k))
  · norm_num

/-- Every square-summable weighted sequence comes from an actual L² function
when the Sobolev order is nonnegative. Surjectivity is constructed, not assumed. -/
theorem weighted_surjective {s : ℝ} (hs : 0 ≤ s) : Function.Surjective (weighted s) := by
  intro u
  let v : FourierL2 := ⟨fun k => (sobolevWeight s k : ℂ)⁻¹ • u k,
    inverseWeight_memℓp hs u⟩
  have hid (k : Frequency) :
      (sobolevWeight s k : ℂ) • fourier (fourier.symm v) k = u k := by
    rw [fourier.apply_symm_apply]
    change (sobolevWeight s k : ℂ) • ((sobolevWeight s k : ℂ)⁻¹ • u k) = u k
    have hw : (sobolevWeight s k : ℂ) ≠ 0 := by
      exact_mod_cast (sobolevWeight_pos s k).ne'
    simp only [smul_smul, mul_inv_cancel₀ hw, one_smul]
  have hv : HasOrder s (fourier.symm v) := by
    unfold HasOrder
    simpa only [hid] using lp.memℓp u
  refine ⟨⟨fourier.symm v, hv⟩, ?_⟩
  apply lp.ext
  funext k
  exact hid k

def weightedIsometry (s : ℝ) : Sobolev s →ₗᵢ[ℂ] FourierL2 where
  toLinearMap := weighted s
  norm_map' _ := rfl

/-- Completeness is derived from the constructed surjective isometry. -/
theorem completeSpace_of_nonneg {s : ℝ} (hs : 0 ≤ s) : CompleteSpace (Sobolev s) := by
  exact ((weightedIsometry s).isometry.isUniformInducing.completeSpace_congr
    (weighted_surjective hs)).mpr inferInstance

end TorusSobolev
end FlowAnalysis
