module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TestDivergence
public import FlowAnalysis.ZeroMeanTests

@[expose] public section

/-!
# Actual planar distributional affine representation on rectangles

The compact-test divergence construction proves that an algebraic test
functional with zero distributional gradient is a scalar multiple of the
actual Lebesgue integral. Integration by parts for the actual coordinate
functions then proves that zero distributional Hessian implies an affine
integral representation. No affine representative, mollification convergence,
or test-functional continuity is assumed.

The domain here is an arbitrary nonempty open rectangle in `ℝ × ℝ`.
`DistributionConnected` proves the additional gluing step on connected open
domains using actual restrictions and finite localization of compact tests.
-/

open Set MeasureTheory
open scoped Topology

namespace FlowAnalysis.DistributionAffine2D

open FlowAnalysis.KillingRigidity FlowAnalysis.TestDivergence

abbrev Plane := ℝ × ℝ

def coordinateDirection : Fin 2 → Plane := ![(1, 0), (0, 1)]

@[simp] theorem coordinateDirection_zero : coordinateDirection 0 = (1, 0) := rfl
@[simp] theorem coordinateDirection_one : coordinateDirection 1 = (0, 1) := rfl

noncomputable def integralFunctional (s : Set Plane) : TestFunctional s :=
  (SchwartzMap.integralCLM ℝ volume).toLinearMap.comp (localTests s).subtype

@[simp] theorem integralFunctional_apply (s : Set Plane) (φ : localTests s) :
    integralFunctional s φ = ∫ p, (φ : SchwartzMap Plane ℝ) p := rfl

theorem exists_normalized_local_test {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ ψ : localTests (Ioo a b ×ˢ Ioo c d),
      integralFunctional (Ioo a b ×ˢ Ioo c d) ψ = 1 := by
  have hne : (Ioo a b ×ˢ Ioo c d).Nonempty := by
    obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
    obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hcd
    exact ⟨(x, y), hx, hy⟩
  obtain ⟨ψ, hψ, _, hψone⟩ := FlowAnalysis.ZeroMeanTests.exists_normalized_test
    (isOpen_Ioo.prod isOpen_Ioo) hne
  exact ⟨testOfSmoothCompact hψ.1 hψ.2.1 hψ.2.2, hψone⟩

theorem integral_testDerivative_eq_zero {s : Set Plane} (φ : localTests s) (v : Plane) :
    integralFunctional s (testDerivative s v φ) = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Plane => (1 : ℝ))
    (g := (φ : SchwartzMap Plane ℝ)) (v := v)
    (by simp)
    ((testDerivative s v φ : SchwartzMap Plane ℝ).integrable.const_mul 1)
    ((φ : SchwartzMap Plane ℝ).integrable.const_mul 1)
    (fun _ _ => differentiableAt_const (1 : ℝ))
    (fun _ _ => (φ : SchwartzMap Plane ℝ).differentiableAt)
  change (∫ p, fderiv ℝ (φ : SchwartzMap Plane ℝ) p v) = 0
  simpa using h

theorem distributionDerivative_integralFunctional (s : Set Plane) (v : Plane) :
    distributionDerivative v (integralFunctional s) = 0 := by
  ext φ
  simp only [distributionDerivative_apply, integral_testDerivative_eq_zero,
    neg_zero, LinearMap.zero_apply]

theorem annihilates_zero_integral_of_gradient_eq_zero {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (T : TestFunctional (Ioo a b ×ˢ Ioo c d))
    (hTx : distributionDerivative (1, 0) T = 0)
    (hTy : distributionDerivative (0, 1) T = 0)
    (φ : localTests (Ioo a b ×ˢ Ioo c d))
    (hφ : integralFunctional (Ioo a b ×ˢ Ioo c d) φ = 0) : T φ = 0 := by
  obtain ⟨F, G, hdiv⟩ := exists_local_test_divergence hab hcd φ hφ
  have hx := LinearMap.congr_fun hTx F
  have hy := LinearMap.congr_fun hTy G
  simp only [distributionDerivative_apply, LinearMap.zero_apply, neg_eq_zero] at hx hy
  rw [← hdiv, map_add, hx, hy, zero_add]

/-- Zero distributional gradient on a rectangle forces an actual constant
Lebesgue-integral representative, even for arbitrary algebraic test functionals. -/
theorem gradient_eq_zero_iff_constant {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (T : TestFunctional (Ioo a b ×ˢ Ioo c d)) :
    (distributionDerivative (1, 0) T = 0 ∧ distributionDerivative (0, 1) T = 0) ↔
      ∃ k : ℝ, T = k • integralFunctional (Ioo a b ×ˢ Ioo c d) := by
  constructor
  · rintro ⟨hTx, hTy⟩
    obtain ⟨ψ, hψ⟩ := exists_normalized_local_test hab hcd
    refine ⟨T ψ, ?_⟩
    ext φ
    have hz : integralFunctional (Ioo a b ×ˢ Ioo c d)
        (φ - integralFunctional (Ioo a b ×ˢ Ioo c d) φ • ψ) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, hψ, mul_one, sub_self]
    have ha := annihilates_zero_integral_of_gradient_eq_zero hab hcd T hTx hTy _ hz
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at ha
    simpa only [LinearMap.smul_apply, smul_eq_mul, mul_comm] using ha
  · rintro ⟨k, rfl⟩
    constructor <;>
      rw [distributionDerivative_smul, distributionDerivative_integralFunctional, smul_zero]

theorem integrable_linear_mul_test {s : Set Plane} (ℓ : Plane →L[ℝ] ℝ)
    (φ : localTests s) : Integrable (fun p => ℓ p * (φ : SchwartzMap Plane ℝ) p) :=
  (ℓ.continuous.mul (φ : SchwartzMap Plane ℝ).continuous).integrable_of_hasCompactSupport
    φ.property.1.mul_left

/-- Integration against a genuine continuous linear coordinate function. -/
noncomputable def coordinateFunctional (s : Set Plane) (ℓ : Plane →L[ℝ] ℝ) :
    TestFunctional s where
  toFun φ := ∫ p, ℓ p * (φ : SchwartzMap Plane ℝ) p
  map_add' φ ψ := by
    simp only [Submodule.coe_add, add_apply, mul_add]
    exact integral_add (integrable_linear_mul_test ℓ φ) (integrable_linear_mul_test ℓ ψ)
  map_smul' k φ := by
    simp only [Submodule.coe_smul, smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ k]
    exact integral_const_mul _ _

@[simp] theorem coordinateFunctional_apply (s : Set Plane) (ℓ : Plane →L[ℝ] ℝ)
    (φ : localTests s) :
    coordinateFunctional s ℓ φ = ∫ p, ℓ p * (φ : SchwartzMap Plane ℝ) p := rfl

theorem distributionDerivative_coordinateFunctional (s : Set Plane)
    (ℓ : Plane →L[ℝ] ℝ) (v : Plane) :
    distributionDerivative v (coordinateFunctional s ℓ) = ℓ v • integralFunctional s := by
  ext φ
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := ℓ) (g := (φ : SchwartzMap Plane ℝ)) (v := v)
    (by simpa only [ContinuousLinearMap.fderiv] using
      (((φ : SchwartzMap Plane ℝ).integrable : Integrable (φ : SchwartzMap Plane ℝ)).const_mul (ℓ v)))
    (integrable_linear_mul_test ℓ (testDerivative s v φ))
    (integrable_linear_mul_test ℓ φ) (fun _ _ => ℓ.differentiableAt)
    (fun _ _ => (φ : SchwartzMap Plane ℝ).differentiableAt)
  change -(∫ p, ℓ p * fderiv ℝ (φ : SchwartzMap Plane ℝ) p v) =
    ℓ v * (∫ p, (φ : SchwartzMap Plane ℝ) p)
  rw [h]
  simp only [ContinuousLinearMap.fderiv, neg_neg, integral_const_mul]

noncomputable def xFunctional (s : Set Plane) : TestFunctional s :=
  coordinateFunctional s (ContinuousLinearMap.fst ℝ ℝ ℝ)

noncomputable def yFunctional (s : Set Plane) : TestFunctional s :=
  coordinateFunctional s (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem distributionDerivative_xFunctional (s : Set Plane) (v : Plane) :
    distributionDerivative v (xFunctional s) = v.1 • integralFunctional s :=
  distributionDerivative_coordinateFunctional s _ v

@[simp] theorem distributionDerivative_yFunctional (s : Set Plane) (v : Plane) :
    distributionDerivative v (yFunctional s) = v.2 • integralFunctional s :=
  distributionDerivative_coordinateFunctional s _ v

theorem derivative_affine (s : Set Plane) (α β γ : ℝ) (v : Plane) :
    distributionDerivative v
      (α • integralFunctional s + β • xFunctional s + γ • yFunctional s) =
      (β * v.1 + γ * v.2) • integralFunctional s := by
  simp only [distributionDerivative_add, distributionDerivative_smul,
    distributionDerivative_integralFunctional, distributionDerivative_xFunctional,
    distributionDerivative_yFunctional, smul_zero, zero_add, smul_smul, add_smul]

/-- The full actual zero-Hessian-to-affine bridge on a nonempty open rectangle. -/
theorem hessian_eq_zero_iff_affine {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (T : TestFunctional (Ioo a b ×ˢ Ioo c d)) :
    (∀ i j : Fin 2, distributionDerivative (coordinateDirection i)
      (distributionDerivative (coordinateDirection j) T) = 0) ↔
      ∃ α β γ : ℝ, T = α • integralFunctional (Ioo a b ×ˢ Ioo c d) +
        β • xFunctional (Ioo a b ×ˢ Ioo c d) + γ • yFunctional (Ioo a b ×ˢ Ioo c d) := by
  constructor
  · intro hT
    obtain ⟨β, hβ⟩ := (gradient_eq_zero_iff_constant hab hcd
      (distributionDerivative (1, 0) T)).mp ⟨hT 0 0, hT 1 0⟩
    obtain ⟨γ, hγ⟩ := (gradient_eq_zero_iff_constant hab hcd
      (distributionDerivative (0, 1) T)).mp ⟨hT 0 1, hT 1 1⟩
    let U := T + (-β) • xFunctional (Ioo a b ×ˢ Ioo c d) +
      (-γ) • yFunctional (Ioo a b ×ˢ Ioo c d)
    have hUx : distributionDerivative (1, 0) U = 0 := by
      simp only [U, distributionDerivative_add, distributionDerivative_smul,
        distributionDerivative_xFunctional, distributionDerivative_yFunctional,
        hβ, one_smul, zero_smul, smul_zero, add_zero]
      module
    have hUy : distributionDerivative (0, 1) U = 0 := by
      simp only [U, distributionDerivative_add, distributionDerivative_smul,
        distributionDerivative_xFunctional, distributionDerivative_yFunctional,
        hγ, one_smul, zero_smul, smul_zero, add_zero]
      module
    obtain ⟨α, hα⟩ := (gradient_eq_zero_iff_constant hab hcd U).mp ⟨hUx, hUy⟩
    refine ⟨α, β, γ, ?_⟩
    dsimp [U] at hα
    calc
      T = (T + (-β) • xFunctional (Ioo a b ×ˢ Ioo c d) +
          (-γ) • yFunctional (Ioo a b ×ˢ Ioo c d)) +
          β • xFunctional (Ioo a b ×ˢ Ioo c d) + γ • yFunctional (Ioo a b ×ˢ Ioo c d) := by
        module
      _ = _ := by rw [hα]
  · rintro ⟨α, β, γ, rfl⟩ i j
    rw [derivative_affine, distributionDerivative_smul,
      distributionDerivative_integralFunctional, smul_zero]

theorem affine_functional_apply (s : Set Plane) (α β γ : ℝ) (φ : localTests s) :
    (α • integralFunctional s + β • xFunctional s + γ • yFunctional s) φ =
      ∫ p, (α + β * p.1 + γ * p.2) * (φ : SchwartzMap Plane ℝ) p := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    integralFunctional_apply, xFunctional, yFunctional, coordinateFunctional_apply]
  change α * (∫ p, (φ : SchwartzMap Plane ℝ) p) +
      β * (∫ p, p.1 * (φ : SchwartzMap Plane ℝ) p) +
      γ * (∫ p, p.2 * (φ : SchwartzMap Plane ℝ) p) =
    ∫ p, (α + β * p.1 + γ * p.2) * (φ : SchwartzMap Plane ℝ) p
  simp_rw [add_mul, mul_assoc]
  have hi0 : Integrable (fun p => α * (φ : SchwartzMap Plane ℝ) p) :=
    (φ : SchwartzMap Plane ℝ).integrable.const_mul α
  have hi1 : Integrable (fun p => β * (p.1 * (φ : SchwartzMap Plane ℝ) p)) :=
    (integrable_linear_mul_test (ContinuousLinearMap.fst ℝ ℝ ℝ) φ).const_mul β
  have hi2 : Integrable (fun p => γ * (p.2 * (φ : SchwartzMap Plane ℝ) p)) :=
    (integrable_linear_mul_test (ContinuousLinearMap.snd ℝ ℝ ℝ) φ).const_mul γ
  rw [integral_add (f := fun p => α * (φ : SchwartzMap Plane ℝ) p +
      β * (p.1 * (φ : SchwartzMap Plane ℝ) p)) (hi0.add hi1) hi2,
    integral_add hi0 hi1,
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- Affine representation with an actual Lebesgue integral of the affine
function, rather than a formal basis of functionals. -/
theorem affine_integral_representation {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (T : TestFunctional (Ioo a b ×ˢ Ioo c d))
    (hT : ∀ i j : Fin 2, distributionDerivative (coordinateDirection i)
      (distributionDerivative (coordinateDirection j) T) = 0) :
    ∃ α β γ : ℝ, ∀ φ : localTests (Ioo a b ×ˢ Ioo c d),
      T φ = ∫ p, (α + β * p.1 + γ * p.2) * (φ : SchwartzMap Plane ℝ) p := by
  obtain ⟨α, β, γ, h⟩ := (hessian_eq_zero_iff_affine hab hcd T).mp hT
  refine ⟨α, β, γ, fun φ => ?_⟩
  rw [h]
  exact affine_functional_apply _ α β γ φ

end FlowAnalysis.DistributionAffine2D
