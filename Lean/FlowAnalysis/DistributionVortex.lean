module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DistributionConnectedKilling
public import FlowAnalysis.VortexMoments

@[expose] public section

/-!
# Actual stress-and-vortex annihilators of vector local tests

Vector tests are pairs of genuine compact smooth scalar tests. The three
constant symmetric stress directions give the actual vector fields
`(∂x φ, 0)`, `(0, ∂y φ)`, and `(∂y φ, ∂x φ)`. Their annihilation makes the
component functionals a distributional Killing field. The connected-domain
rigidity theorem therefore applies to an arbitrary algebraic linear
functional on vector tests. Its pairing with the actual seed vortex removes
the rotation by the proved positive angular moment.

The resulting functional factors through the two actual component integrals.
No continuity on a test-function topology, distributional representation of
a Sobolev dual, or prior regularity of the annihilator is required.
-/

open Set MeasureTheory
open scoped Topology

namespace FlowAnalysis.DistributionVortex

open FlowAnalysis.KillingRigidity FlowAnalysis.DistributionAffine2D

abbrev Plane := ℝ × ℝ
abbrev VectorTests (O : Set Plane) := localTests O × localTests O

def vectorField {O : Set Plane} (v : VectorTests O) (p : Plane) : Plane :=
  ((v.1 : SchwartzMap Plane ℝ) p, (v.2 : SchwartzMap Plane ℝ) p)

theorem vectorField_contDiff {O : Set Plane} (v : VectorTests O) :
    ContDiff ℝ (⊤ : ℕ∞) (vectorField v) :=
  ((v.1 : SchwartzMap Plane ℝ).smooth ⊤).prodMk ((v.2 : SchwartzMap Plane ℝ).smooth ⊤)

theorem vectorField_hasCompactSupport {O : Set Plane} (v : VectorTests O) :
    HasCompactSupport (vectorField v) :=
  v.1.property.1.comp₂_left v.2.property.1 (m := fun x y : ℝ => (x, y)) rfl

theorem vectorField_tsupport_subset {O : Set Plane} (v : VectorTests O) :
    tsupport (vectorField v) ⊆ O := by
  apply Subset.trans _ (union_subset v.1.property.2 v.2.property.2)
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro p hp
  by_cases h₁ : (v.1 : SchwartzMap Plane ℝ) p = 0
  · right
    apply subset_tsupport _
    intro h₂
    exact hp (Prod.ext h₁ h₂)
  · exact Or.inl (subset_tsupport _ h₁)

theorem vectorField_integrable {O : Set Plane} (v : VectorTests O) :
    Integrable (vectorField v) :=
  (v.1 : SchwartzMap Plane ℝ).integrable.prodMk (v.2 : SchwartzMap Plane ℝ).integrable

theorem vectorField_integral {O : Set Plane} (v : VectorTests O) :
    (∫ p, vectorField v p) = (integralFunctional O v.1, integralFunctional O v.2) :=
  integral_pair (v.1 : SchwartzMap Plane ℝ).integrable (v.2 : SchwartzMap Plane ℝ).integrable

theorem zero_integral_iff_component_integrals_zero {O : Set Plane} (v : VectorTests O) :
    (∫ p, vectorField v p) = 0 ↔
      integralFunctional O v.1 = 0 ∧ integralFunctional O v.2 = 0 := by
  rw [vectorField_integral]
  exact Prod.ext_iff

theorem fst_tsupport_subset (f : Plane → Plane) :
    tsupport (fun p => (f p).1) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  apply subset_tsupport _
  intro hz
  exact hp (congrArg Prod.fst hz)

theorem snd_tsupport_subset (f : Plane → Plane) :
    tsupport (fun p => (f p).2) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  apply subset_tsupport _
  intro hz
  exact hp (congrArg Prod.snd hz)

/-- An actual smooth compact vector function is bundled by its two actual
components; the support of neither component exceeds the vector support. -/
noncomputable def vectorTestOfSmoothCompact {O : Set Plane} {f : Plane → Plane}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ O) :
    VectorTests O :=
  (testOfSmoothCompact hf.fst (hc.comp_left (g := Prod.fst) rfl)
      ((fst_tsupport_subset f).trans hs),
    testOfSmoothCompact hf.snd (hc.comp_left (g := Prod.snd) rfl)
      ((snd_tsupport_subset f).trans hs))

@[simp] theorem vectorField_vectorTestOfSmoothCompact {O : Set Plane} {f : Plane → Plane}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ O) :
    vectorField (vectorTestOfSmoothCompact hf hc hs) = f := rfl

/-- Actual divergences of the three basis matrices of symmetric two-by-two
constant stresses, multiplied by a genuine scalar test. -/
noncomputable def stressXX (O : Set Plane) (φ : localTests O) : VectorTests O :=
  (testDerivative O (1, 0) φ, 0)

noncomputable def stressYY (O : Set Plane) (φ : localTests O) : VectorTests O :=
  (0, testDerivative O (0, 1) φ)

noncomputable def stressXY (O : Set Plane) (φ : localTests O) : VectorTests O :=
  (testDerivative O (0, 1) φ, testDerivative O (1, 0) φ)

theorem stressXX_component_integrals_zero (O : Set Plane) (φ : localTests O) :
    integralFunctional O (stressXX O φ).1 = 0 ∧ integralFunctional O (stressXX O φ).2 = 0 :=
  ⟨integral_testDerivative_eq_zero φ (1, 0), map_zero _⟩

theorem stressYY_component_integrals_zero (O : Set Plane) (φ : localTests O) :
    integralFunctional O (stressYY O φ).1 = 0 ∧ integralFunctional O (stressYY O φ).2 = 0 :=
  ⟨map_zero _, integral_testDerivative_eq_zero φ (0, 1)⟩

theorem stressXY_component_integrals_zero (O : Set Plane) (φ : localTests O) :
    integralFunctional O (stressXY O φ).1 = 0 ∧ integralFunctional O (stressXY O φ).2 = 0 :=
  ⟨integral_testDerivative_eq_zero φ (0, 1), integral_testDerivative_eq_zero φ (1, 0)⟩

noncomputable def symmetricStressDivergence (O : Set Plane) (a b c : ℝ)
    (φ : localTests O) : VectorTests O :=
  (a • testDerivative O (1, 0) φ + b • testDerivative O (0, 1) φ,
    b • testDerivative O (1, 0) φ + c • testDerivative O (0, 1) φ)

theorem symmetricStressDivergence_decomposition (O : Set Plane) (a b c : ℝ)
    (φ : localTests O) :
    symmetricStressDivergence O a b c φ =
      a • stressXX O φ + b • stressXY O φ + c • stressYY O φ := by
  apply Prod.ext <;> simp [symmetricStressDivergence, stressXX, stressYY, stressXY]

@[simp] theorem vectorField_symmetricStressDivergence (O : Set Plane) (a b c : ℝ)
    (φ : localTests O) (p : Plane) :
    vectorField (symmetricStressDivergence O a b c φ) p =
      (a * fderiv ℝ (φ : SchwartzMap Plane ℝ) p (1, 0) +
        b * fderiv ℝ (φ : SchwartzMap Plane ℝ) p (0, 1),
       b * fderiv ℝ (φ : SchwartzMap Plane ℝ) p (1, 0) +
        c * fderiv ℝ (φ : SchwartzMap Plane ℝ) p (0, 1)) := rfl

noncomputable def componentFunctionals {O : Set Plane} (L : VectorTests O →ₗ[ℝ] ℝ) :
    Fin 2 → TestFunctional O :=
  ![L.comp (LinearMap.inl ℝ (localTests O) (localTests O)),
    L.comp (LinearMap.inr ℝ (localTests O) (localTests O))]

@[simp] theorem componentFunctionals_zero_apply {O : Set Plane}
    (L : VectorTests O →ₗ[ℝ] ℝ) (φ : localTests O) :
    componentFunctionals L 0 φ = L (φ, 0) := rfl

@[simp] theorem componentFunctionals_one_apply {O : Set Plane}
    (L : VectorTests O →ₗ[ℝ] ℝ) (φ : localTests O) :
    componentFunctionals L 1 φ = L (0, φ) := rfl

theorem scalar_pair_eq_components {O : Set Plane} (L : VectorTests O →ₗ[ℝ] ℝ)
    (v : VectorTests O) : L v = componentFunctionals L 0 v.1 + componentFunctionals L 1 v.2 := by
  change L v = L (v.1, 0) + L (0, v.2)
  rw [← map_add]
  congr 1
  ext <;> simp

/-- Annihilation of the three actual symmetric stress divergences forces
the exact distributional Killing equation for the component functionals. -/
theorem strain_zero_of_stress_annihilation {O : Set Plane}
    (L : VectorTests O →ₗ[ℝ] ℝ)
    (hXX : ∀ φ, L (stressXX O φ) = 0)
    (hYY : ∀ φ, L (stressYY O φ) = 0)
    (hXY : ∀ φ, L (stressXY O φ) = 0) :
    ∀ i j, distributionStrain coordinateDirection (componentFunctionals L) i j = 0 := by
  have hxx : distributionDerivative (1, 0) (componentFunctionals L 0) = 0 := by
    ext φ
    change -L (stressXX O φ) = 0
    rw [hXX, neg_zero]
  have hyy : distributionDerivative (0, 1) (componentFunctionals L 1) = 0 := by
    ext φ
    change -L (stressYY O φ) = 0
    rw [hYY, neg_zero]
  have hxy : distributionDerivative (1, 0) (componentFunctionals L 1) +
      distributionDerivative (0, 1) (componentFunctionals L 0) = 0 := by
    ext φ
    change -L (0, testDerivative O (1, 0) φ) +
      -L (testDerivative O (0, 1) φ, 0) = 0
    have h : L (testDerivative O (0, 1) φ, 0) + L (0, testDerivative O (1, 0) φ) = 0 := by
      rw [← map_add]
      simpa only [stressXY, Prod.mk_add_mk, add_zero, zero_add] using hXY φ
    linarith
  intro i j
  fin_cases i <;> fin_cases j
  · change (1 / 2 : ℝ) • (distributionDerivative (1, 0) (componentFunctionals L 0) +
      distributionDerivative (1, 0) (componentFunctionals L 0)) = 0
    rw [hxx, add_zero, smul_zero]
  · change (1 / 2 : ℝ) • (distributionDerivative (1, 0) (componentFunctionals L 1) +
      distributionDerivative (0, 1) (componentFunctionals L 0)) = 0
    rw [hxy, smul_zero]
  · change (1 / 2 : ℝ) • (distributionDerivative (0, 1) (componentFunctionals L 0) +
      distributionDerivative (1, 0) (componentFunctionals L 1)) = 0
    rw [add_comm, hxy, smul_zero]
  · change (1 / 2 : ℝ) • (distributionDerivative (0, 1) (componentFunctionals L 1) +
      distributionDerivative (0, 1) (componentFunctionals L 1)) = 0
    rw [hyy, add_zero, smul_zero]

/-- The actual compact seed vortex, bundled without altering its components. -/
noncomputable def seedVortexTest {O : Set Plane} (R : ℝ) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) : VectorTests O :=
  vectorTestOfSmoothCompact (Cutoff.smallW_contDiff R) (Cutoff.smallW_hasCompactSupport hR) hs

@[simp] theorem seedVortexTest_vectorField {O : Set Plane} (R : ℝ) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) :
    vectorField (seedVortexTest R hR hs) = Cutoff.smallW R := rfl

theorem seedVortexTest_component_integrals_zero {O : Set Plane} (R : ℝ) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) :
    integralFunctional O (seedVortexTest R hR hs).1 = 0 ∧
      integralFunctional O (seedVortexTest R hR hs).2 = 0 :=
  VortexMoments.seed_component_integrals_zero R

theorem seed_support_neighborhood_nonempty {O : Set Plane} {R : ℝ} (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) : O.Nonempty := by
  have hn : Cutoff.smallW R (R / 2, 0) ≠ 0 := by
    intro hz
    have hpos := VortexMoments.angularDensity_pos_at_half_radius hR
    simp [VortexMoments.angularDensity, hz] at hpos
  exact ⟨(R / 2, 0), hs (subset_tsupport _ hn)⟩

theorem integrable_continuous_mul_test {O : Set Plane} {f : Plane → ℝ}
    (hf : Continuous f) (φ : localTests O) :
    Integrable (fun p => f p * (φ : SchwartzMap Plane ℝ) p) :=
  (hf.mul (φ : SchwartzMap Plane ℝ).continuous).integrable_of_hasCompactSupport
    φ.property.1.mul_left

/-- The scalar local-annihilator theorem. Its hypotheses contain only
annihilation of concrete generators, not a distributional representation.
The two constants in the conclusion are derived. -/
theorem annihilator_factors_through_component_integrals {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (L : VectorTests O →ₗ[ℝ] ℝ)
    (hXX : ∀ φ, L (stressXX O φ) = 0)
    (hYY : ∀ φ, L (stressYY O φ) = 0)
    (hXY : ∀ φ, L (stressXY O φ) = 0)
    (hW : L (seedVortexTest R hR hs) = 0) :
    ∃ a b : ℝ, ∀ v : VectorTests O,
      L v = a * integralFunctional O v.1 + b * integralFunctional O v.2 := by
  have hstrain := strain_zero_of_stress_annihilation L hXX hYY hXY
  obtain ⟨a, b, ω, h₀, h₁⟩ := DistributionConnectedKilling.killing_integral_representation
    hO hconn (seed_support_neighborhood_nonempty hR hs) (componentFunctionals L) hstrain
  let W := seedVortexTest R hR hs
  have hi₀ : Integrable (fun p : Plane => (a - ω * p.2) * (Cutoff.smallW R p).1) :=
    integrable_continuous_mul_test
      (continuous_const.sub (continuous_const.mul continuous_snd)) W.1
  have hi₁ : Integrable (fun p : Plane => (b + ω * p.1) * (Cutoff.smallW R p).2) :=
    integrable_continuous_mul_test
      (continuous_const.add (continuous_const.mul continuous_fst)) W.2
  have hpair : (∫ p : Plane, (a - ω * p.2) * (Cutoff.smallW R p).1 +
      (b + ω * p.1) * (Cutoff.smallW R p).2) = 0 := by
    rw [integral_add hi₀ hi₁]
    have hw := scalar_pair_eq_components L W
    rw [h₀, h₁] at hw
    exact hw.symm.trans hW
  have hω := VortexMoments.rigid_pairing_zero_forces_zero_rotation hR a b ω hpair
  subst ω
  refine ⟨a, b, fun v => ?_⟩
  rw [scalar_pair_eq_components, h₀, h₁]
  simp only [zero_mul, sub_zero, add_zero, integral_const_mul, integralFunctional_apply]

/-- Every componentwise zero-mean vector test is annihilated. -/
theorem annihilates_zero_mean_of_stress_and_vortex {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (L : VectorTests O →ₗ[ℝ] ℝ)
    (hXX : ∀ φ, L (stressXX O φ) = 0)
    (hYY : ∀ φ, L (stressYY O φ) = 0)
    (hXY : ∀ φ, L (stressXY O φ) = 0)
    (hW : L (seedVortexTest R hR hs) = 0)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) : L v = 0 := by
  obtain ⟨a, b, h⟩ := annihilator_factors_through_component_integrals
    hO hconn hR hs L hXX hYY hXY hW
  rw [h v, hv₀, hv₁, mul_zero, mul_zero, zero_add]

/-- Equivalent formulation with the actual vector Lebesgue integral. -/
theorem annihilates_zero_integral_of_stress_and_vortex {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (L : VectorTests O →ₗ[ℝ] ℝ)
    (hXX : ∀ φ, L (stressXX O φ) = 0)
    (hYY : ∀ φ, L (stressYY O φ) = 0)
    (hXY : ∀ φ, L (stressXY O φ) = 0)
    (hW : L (seedVortexTest R hR hs) = 0)
    (v : VectorTests O) (hv : (∫ p, vectorField v p) = 0) : L v = 0 := by
  obtain ⟨hv₀, hv₁⟩ := (zero_integral_iff_component_integrals_zero v).mp hv
  exact annihilates_zero_mean_of_stress_and_vortex hO hconn hR hs L hXX hYY hXY hW v hv₀ hv₁

end FlowAnalysis.DistributionVortex
