module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TestPrimitive

@[expose] public section

/-!
# Distributional affine rigidity on an interval

This file proves an actual distributional representation theorem on a real
interval. Tests are genuine compactly supported smooth functions. No
continuity of the test functional is needed: the explicitly constructed
compact primitive proves the required range statement algebraically.

The one-dimensional conclusion is a complete special case of the local
zero-Hessian-to-affine bridge. It does not claim to settle the corresponding
two-dimensional bridge used in this construction's Navier--Stokes argument.
-/

open Set MeasureTheory
open scoped Topology

namespace FlowAnalysis.DistributionAffine

open FlowAnalysis.KillingRigidity FlowAnalysis.TestPrimitive

/-- The actual Lebesgue integral restricted to genuine local tests. -/
noncomputable def integralFunctional (s : Set ℝ) : TestFunctional s :=
  (SchwartzMap.integralCLM ℝ volume).toLinearMap.comp (localTests s).subtype

@[simp] theorem integralFunctional_apply (s : Set ℝ) (φ : localTests s) :
    integralFunctional s φ = ∫ x, (φ : SchwartzMap ℝ ℝ) x := rfl

theorem exists_normalized_local_test {a b : ℝ} (hab : a < b) :
    ∃ ψ : localTests (Ioo a b), integralFunctional (Ioo a b) ψ = 1 := by
  let c := (a + b) / 2
  let ε := (b - a) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let bump : ContDiffBump c := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hs : tsupport (bump.normed volume) ⊆ Ioo a b := by
    rw [bump.tsupport_normed_eq]
    intro x hx
    have hd : |x - c| ≤ ε / 2 := by simpa only [Metric.mem_closedBall, Real.dist_eq, bump] using hx
    have hbds := abs_le.mp hd
    dsimp [c, ε] at hbds
    constructor <;> linarith
  refine ⟨testOfSmoothCompact bump.contDiff_normed bump.hasCompactSupport_normed hs, ?_⟩
  exact bump.integral_normed

theorem integral_testDerivative_eq_zero {s : Set ℝ} (φ : localTests s) :
    integralFunctional s (testDerivative s 1 φ) = 0 := by
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (φ : SchwartzMap ℝ ℝ).hasDerivAt x)
    ((testDerivative s 1 φ : SchwartzMap ℝ ℝ).integrable)
    ((φ : SchwartzMap ℝ ℝ).integrable)

theorem distributionDerivative_integralFunctional (s : Set ℝ) :
    distributionDerivative 1 (integralFunctional s) = 0 := by
  ext φ
  simp only [distributionDerivative_apply, integral_testDerivative_eq_zero, neg_zero,
    LinearMap.zero_apply]

/-- Zero distributional derivative annihilates every zero-integral test.
The compact primitive supplying the test preimage is constructed, not assumed. -/
theorem annihilates_zero_integral_of_derivative_eq_zero {a b : ℝ} (hab : a < b)
    (T : TestFunctional (Ioo a b)) (hT : distributionDerivative 1 T = 0)
    (φ : localTests (Ioo a b)) (hφ : integralFunctional (Ioo a b) φ = 0) :
    T φ = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_local_test_primitive hab φ hφ
  have h := LinearMap.congr_fun hT ψ
  simp only [distributionDerivative_apply, LinearMap.zero_apply, neg_eq_zero] at h
  simpa only [hψ] using h

/-- An arbitrary algebraic test functional with zero derivative on a
nonempty interval is integration against an actual constant. -/
theorem derivative_eq_zero_iff_constant {a b : ℝ} (hab : a < b)
    (T : TestFunctional (Ioo a b)) :
    distributionDerivative 1 T = 0 ↔
      ∃ c : ℝ, T = c • integralFunctional (Ioo a b) := by
  constructor
  · intro hT
    obtain ⟨ψ, hψ⟩ := exists_normalized_local_test hab
    refine ⟨T ψ, ?_⟩
    ext φ
    have hz : integralFunctional (Ioo a b)
        (φ - integralFunctional (Ioo a b) φ • ψ) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, hψ, mul_one, sub_self]
    have ha := annihilates_zero_integral_of_derivative_eq_zero hab T hT _ hz
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at ha
    simpa only [LinearMap.smul_apply, smul_eq_mul, mul_comm] using ha
  · rintro ⟨c, rfl⟩
    rw [distributionDerivative_smul, distributionDerivative_integralFunctional, smul_zero]

theorem integrable_coordinate_mul_test {s : Set ℝ} (φ : localTests s) :
    Integrable (fun x => x * (φ : SchwartzMap ℝ ℝ) x) :=
  (continuous_id.mul (φ : SchwartzMap ℝ ℝ).continuous).integrable_of_hasCompactSupport
    φ.property.1.mul_left

/-- Integration against the actual coordinate function. -/
noncomputable def coordinateFunctional (s : Set ℝ) : TestFunctional s where
  toFun φ := ∫ x, x * (φ : SchwartzMap ℝ ℝ) x
  map_add' φ ψ := by
    simp only [Submodule.coe_add, add_apply, mul_add]
    exact integral_add (integrable_coordinate_mul_test φ) (integrable_coordinate_mul_test ψ)
  map_smul' c φ := by
    simp only [Submodule.coe_smul, smul_apply, smul_eq_mul,
      RingHom.id_apply]
    simp_rw [mul_left_comm _ c]
    exact integral_const_mul _ _

@[simp] theorem coordinateFunctional_apply (s : Set ℝ) (φ : localTests s) :
    coordinateFunctional s φ = ∫ x, x * (φ : SchwartzMap ℝ ℝ) x := rfl

theorem coordinate_testDerivative_eq_neg_integral {s : Set ℝ} (φ : localTests s) :
    coordinateFunctional s (testDerivative s 1 φ) = - integralFunctional s φ := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun (x : ℝ) _ => hasDerivAt_id x)
    (fun (x : ℝ) _ => (φ : SchwartzMap ℝ ℝ).hasDerivAt x)
    (integrable_coordinate_mul_test (testDerivative s 1 φ))
    (by
      change Integrable (fun x => 1 * (φ : SchwartzMap ℝ ℝ) x)
      simpa only [one_mul] using
        ((φ : SchwartzMap ℝ ℝ).integrable : Integrable (φ : SchwartzMap ℝ ℝ)))
    (integrable_coordinate_mul_test φ)
  simpa only [coordinateFunctional_apply, integralFunctional_apply, testDerivative_apply,
    fderiv_apply_one_eq_deriv, id_eq, one_mul] using h

theorem distributionDerivative_coordinateFunctional (s : Set ℝ) :
    distributionDerivative 1 (coordinateFunctional s) = integralFunctional s := by
  ext φ
  simp only [distributionDerivative_apply, coordinate_testDerivative_eq_neg_integral, neg_neg]

/-- A zero second distributional derivative implies an actual affine
Lebesgue-integral representation. The affine coefficients are conclusions. -/
theorem second_derivative_eq_zero_iff_affine {a b : ℝ} (hab : a < b)
    (T : TestFunctional (Ioo a b)) :
    distributionDerivative 1 (distributionDerivative 1 T) = 0 ↔
      ∃ c d : ℝ, T = c • integralFunctional (Ioo a b) +
        d • coordinateFunctional (Ioo a b) := by
  constructor
  · intro hT
    obtain ⟨d, hd⟩ := (derivative_eq_zero_iff_constant hab (distributionDerivative 1 T)).mp hT
    have hz : distributionDerivative 1 (T + (-d) • coordinateFunctional (Ioo a b)) = 0 := by
      rw [distributionDerivative_add, distributionDerivative_smul,
        distributionDerivative_coordinateFunctional, hd,
        neg_smul d (integralFunctional (Ioo a b)), add_neg_cancel]
    obtain ⟨c, hc⟩ := (derivative_eq_zero_iff_constant hab _).mp hz
    refine ⟨c, d, ?_⟩
    rw [neg_smul d (coordinateFunctional (Ioo a b)), ← sub_eq_add_neg] at hc
    exact (sub_eq_iff_eq_add).mp hc
  · rintro ⟨c, d, rfl⟩
    rw [distributionDerivative_add, distributionDerivative_smul,
      distributionDerivative_integralFunctional, smul_zero, zero_add,
      distributionDerivative_smul, distributionDerivative_coordinateFunctional,
      distributionDerivative_smul, distributionDerivative_integralFunctional, smul_zero]

/-- Pointwise test-integral form of the preceding representation theorem. -/
theorem affine_integral_representation {a b : ℝ} (hab : a < b)
    (T : TestFunctional (Ioo a b))
    (hT : distributionDerivative 1 (distributionDerivative 1 T) = 0) :
    ∃ c d : ℝ, ∀ φ : localTests (Ioo a b),
      T φ = ∫ x, (c + d * x) * (φ : SchwartzMap ℝ ℝ) x := by
  obtain ⟨c, d, h⟩ := (second_derivative_eq_zero_iff_affine hab T).mp hT
  refine ⟨c, d, fun φ => ?_⟩
  rw [h]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    integralFunctional_apply, coordinateFunctional_apply]
  simp_rw [add_mul, mul_assoc]
  rw [integral_add ((φ : SchwartzMap ℝ ℝ).integrable.const_mul c)
    ((integrable_coordinate_mul_test φ).const_mul d), integral_const_mul, integral_const_mul]

end FlowAnalysis.DistributionAffine
