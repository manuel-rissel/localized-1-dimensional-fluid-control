module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DistributionAffine2D
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Three compact tests recover the time-dependent affine coefficients

Use a bump of integral one and the negatives of its coordinate derivatives.
Subtract the two first moments times the corresponding derivative tests
from the original bump. The resulting three moment columns are exactly
the standard coordinate vectors, independently of the time parameter.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionMoments
open Set FlowAnalysis KillingRigidity DistributionAffine2D

variable {s : Set (ℝ × ℝ)}

/-- One unit-mass test produces three tests with the identity moment matrix. -/
theorem three_tests (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ p q r : localTests s, ∀ c a b : ℝ,
      (c • integralFunctional s + a • xFunctional s + b • yFunctional s) p = c ∧
      (c • integralFunctional s + a • xFunctional s + b • yFunctional s) q = a ∧
      (c • integralFunctional s + a • xFunctional s + b • yFunctional s) r = b := by
  obtain ⟨φ,hφ,_,h1⟩ := ZeroMeanTests.exists_normalized_test hs hne
  let u := testOfSmoothCompact hφ.1 hφ.2.1 hφ.2.2
  have hu : integralFunctional s u = 1 := h1
  let q := -testDerivative s (1,0) u
  let r := -testDerivative s (0,1) u
  let p := u - xFunctional s u • q - yFunctional s u • r
  refine ⟨p,q,r,?_⟩
  intro c a b
  let D := c • integralFunctional s + a • xFunctional s + b • yFunctional s
  have hd (v : ℝ × ℝ) : D (-testDerivative s v u) = a*v.1 + b*v.2 := by
    rw [map_neg,← distributionDerivative_apply]
    unfold D
    rw [derivative_affine,LinearMap.smul_apply,hu,smul_eq_mul,mul_one]
  have hq : D q = a := by simpa only [mul_one,mul_zero,add_zero] using hd (1,0)
  have hr : D r = b := by simpa only [mul_one,mul_zero,zero_add] using hd (0,1)
  refine ⟨?_,hq,hr⟩
  change D (u - xFunctional s u • q - yFunctional s u • r) = c
  rw [map_sub,map_sub,map_smul,map_smul,hq,hr]
  simp only [D,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hu]
  ring

/-- Fixed tests extract all three coefficients on the whole time interval. -/
theorem extract (hs : IsOpen s) (hne : s.Nonempty) {I : Set ℝ}
    (T : ℝ → localTests s → ℝ) (c a b : ℝ → ℝ)
    (haff : ∀ t ∈ I, ∀ φ, T t φ =
      (c t • integralFunctional s + a t • xFunctional s + b t • yFunctional s) φ) :
    ∃ p q r : localTests s, ∀ t ∈ I, T t p = c t ∧ T t q = a t ∧ T t r = b t := by
  obtain ⟨p,q,r,h⟩ := three_tests hs hne
  refine ⟨p,q,r,fun t ht => ?_⟩
  rw [haff t ht, haff t ht, haff t ht]
  exact h _ _ _

/-- Weak time differentiability gives the three ordinary scalar derivatives,
including one-sided derivatives at endpoints. -/
theorem coefficient_derivatives (hs : IsOpen s) (hne : s.Nonempty) {I : Set ℝ}
    (T D : ℝ → localTests s → ℝ) (c a b : ℝ → ℝ)
    (haff : ∀ t ∈ I, ∀ φ, T t φ =
      (c t • integralFunctional s + a t • xFunctional s + b t • yFunctional s) φ)
    (hd : ∀ φ, ∀ t ∈ I, HasDerivWithinAt (fun r => T r φ) (D t φ) I t) :
    ∃ p q r : localTests s, ∀ t ∈ I,
      HasDerivWithinAt c (D t p) I t ∧ HasDerivWithinAt a (D t q) I t ∧
      HasDerivWithinAt b (D t r) I t := by
  obtain ⟨p,q,r,h⟩ := extract hs hne T c a b haff
  refine ⟨p,q,r,fun t ht => ?_⟩
  exact ⟨(hd p t ht).congr_of_mem (fun x hx => (h x hx).1.symm) ht,
    (hd q t ht).congr_of_mem (fun x hx => (h x hx).2.1.symm) ht,
    (hd r t ht).congr_of_mem (fun x hx => (h x hx).2.2.symm) ht⟩

theorem scalar_constant {u : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt u 0 (Icc 0 1) t)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t = u 0 := by
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) (C := 0) hd (by simp) (left_mem_Icc.mpr zero_le_one) ht
  simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using h

/-- Once the weak derivative vanishes locally, the intercept and the two
slopes have exactly their initial values throughout the signed step. -/
theorem constant_of_zero_derivative (hs : IsOpen s) (hne : s.Nonempty)
    (T : ℝ → localTests s → ℝ) (c a b : ℝ → ℝ)
    (haff : ∀ t ∈ Icc (0:ℝ) 1, ∀ φ, T t φ =
      (c t • integralFunctional s + a t • xFunctional s + b t • yFunctional s) φ)
    (hd : ∀ φ, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun r => T r φ) 0 (Icc 0 1) t)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    c t = c 0 ∧ a t = a 0 ∧ b t = b 0 := by
  obtain ⟨_,_,_,h⟩ := coefficient_derivatives hs hne T (fun _ _ => 0) c a b haff hd
  exact ⟨scalar_constant (fun x hx => (h x hx).1) t ht,
    scalar_constant (fun x hx => (h x hx).2.1) t ht,
    scalar_constant (fun x hx => (h x hx).2.2) t ht⟩

end ControlFoundations.DistributionMoments
