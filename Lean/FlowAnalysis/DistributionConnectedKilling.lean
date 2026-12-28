module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DistributionConnected

@[expose] public section

/-!
# Actual distributional Killing rigidity on connected open planar domains

The genuine distributional Hessian identity and the connected-domain affine
representation give affine representatives of both components. Evaluating
the vanishing strain against a normalized compact smooth test then fixes
their coefficients: the field is `(a₀ - ω y, a₁ + ω x)`.

All functionals act on actual compactly supported smooth local tests. The
domain can be any nonempty connected open subset of the coordinate plane;
neither a pre-existing affine representative nor a patching hypothesis is
assumed. The result holds even for algebraic test functionals and hence in
particular for distributions.
-/

open Set MeasureTheory
open scoped Topology

namespace FlowAnalysis.DistributionConnectedKilling

open FlowAnalysis.KillingRigidity FlowAnalysis.DistributionAffine2D

abbrev Plane := ℝ × ℝ

/-- Every planar distributional Killing field on a nonempty connected open
domain has an actual translation-plus-rotation representative. -/
theorem killing_functional_representation {O : Set Plane}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hne : O.Nonempty)
    (Z : Fin 2 → TestFunctional O)
    (hstrain : ∀ i j, distributionStrain coordinateDirection Z i j = 0) :
    ∃ a₀ a₁ ω : ℝ,
      Z 0 = a₀ • integralFunctional O + (-ω) • yFunctional O ∧
      Z 1 = a₁ • integralFunctional O + ω • xFunctional O := by
  have hh : ∀ k i j, distributionDerivative (coordinateDirection i)
      (distributionDerivative (coordinateDirection j) (Z k)) = 0 :=
    fun k i j => distribution_hessian_eq_zero coordinateDirection Z hstrain i j k
  obtain ⟨a₀, b₀, c₀, hZ₀⟩ :=
    (DistributionConnected.hessian_eq_zero_iff_affine hO hconn hne (Z 0)).mp (hh 0)
  obtain ⟨a₁, b₁, c₁, hZ₁⟩ :=
    (DistributionConnected.hessian_eq_zero_iff_affine hO hconn hne (Z 1)).mp (hh 1)
  have hx₀ : distributionDerivative (coordinateDirection 0) (Z 0) =
      b₀ • integralFunctional O := by
    rw [hZ₀, derivative_affine]
    simp only [coordinateDirection_zero, mul_one, mul_zero, add_zero]
  have hy₀ : distributionDerivative (coordinateDirection 1) (Z 0) =
      c₀ • integralFunctional O := by
    rw [hZ₀, derivative_affine]
    simp only [coordinateDirection_one, mul_one, mul_zero, zero_add]
  have hx₁ : distributionDerivative (coordinateDirection 0) (Z 1) =
      b₁ • integralFunctional O := by
    rw [hZ₁, derivative_affine]
    simp only [coordinateDirection_zero, mul_one, mul_zero, add_zero]
  have hy₁ : distributionDerivative (coordinateDirection 1) (Z 1) =
      c₁ • integralFunctional O := by
    rw [hZ₁, derivative_affine]
    simp only [coordinateDirection_one, mul_one, mul_zero, zero_add]
  obtain ⟨ψ, hψ⟩ := DistributionRestriction.exists_normalized_local_test hO hne
  have hb₀ : b₀ = 0 := by
    have h := LinearMap.congr_fun (hstrain 0 0) ψ
    change (1 / 2 : ℝ) * (distributionDerivative (coordinateDirection 0) (Z 0) ψ +
      distributionDerivative (coordinateDirection 0) (Z 0) ψ) = 0 at h
    rw [hx₀] at h
    simp only [LinearMap.smul_apply, smul_eq_mul, hψ, mul_one] at h
    linarith
  have hc₁ : c₁ = 0 := by
    have h := LinearMap.congr_fun (hstrain 1 1) ψ
    change (1 / 2 : ℝ) * (distributionDerivative (coordinateDirection 1) (Z 1) ψ +
      distributionDerivative (coordinateDirection 1) (Z 1) ψ) = 0 at h
    rw [hy₁] at h
    simp only [LinearMap.smul_apply, smul_eq_mul, hψ, mul_one] at h
    linarith
  have hc₀ : c₀ = -b₁ := by
    have h := LinearMap.congr_fun (hstrain 0 1) ψ
    change (1 / 2 : ℝ) * (distributionDerivative (coordinateDirection 0) (Z 1) ψ +
      distributionDerivative (coordinateDirection 1) (Z 0) ψ) = 0 at h
    rw [hx₁, hy₀] at h
    simp only [LinearMap.smul_apply, smul_eq_mul, hψ, mul_one] at h
    linarith
  refine ⟨a₀, a₁, b₁, ?_, ?_⟩
  · simpa only [hb₀, hc₀, zero_smul, add_zero] using hZ₀
  · simpa only [hc₁, zero_smul, add_zero] using hZ₁

/-- On every actual local test, the components are given by Lebesgue
integration against `(a₀ - ω y, a₁ + ω x)` throughout the connected domain. -/
theorem killing_integral_representation {O : Set Plane}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hne : O.Nonempty)
    (Z : Fin 2 → TestFunctional O)
    (hstrain : ∀ i j, distributionStrain coordinateDirection Z i j = 0) :
    ∃ a₀ a₁ ω : ℝ,
      (∀ φ : localTests O,
        Z 0 φ = ∫ p, (a₀ - ω * p.2) * (φ : SchwartzMap Plane ℝ) p) ∧
      (∀ φ : localTests O,
        Z 1 φ = ∫ p, (a₁ + ω * p.1) * (φ : SchwartzMap Plane ℝ) p) := by
  obtain ⟨a₀, a₁, ω, hZ₀, hZ₁⟩ := killing_functional_representation hO hconn hne Z hstrain
  refine ⟨a₀, a₁, ω, ?_, ?_⟩
  · intro φ
    rw [hZ₀]
    simpa only [zero_smul, add_zero, zero_mul, neg_mul, ← sub_eq_add_neg] using
      affine_functional_apply O a₀ 0 (-ω) φ
  · intro φ
    rw [hZ₁]
    simpa only [zero_smul, add_zero, zero_mul] using
      affine_functional_apply O a₁ ω 0 φ

end FlowAnalysis.DistributionConnectedKilling
