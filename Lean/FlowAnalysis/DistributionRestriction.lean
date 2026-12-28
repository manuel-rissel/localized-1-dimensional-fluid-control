module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DistributionAffine2D

@[expose] public section

/-!
# Restricting genuine local test functionals and comparing local constants

Inclusion of supports gives an actual linear inclusion between the local
test spaces. Restriction is composition with this inclusion and commutes
with genuine distributional differentiation. Two local constant
representations of the same functional agree on any nonempty open overlap,
as witnessed by a normalized compact smooth test in that overlap.
-/

open Set MeasureTheory
open scoped Topology

namespace FlowAnalysis.DistributionRestriction

open FlowAnalysis.KillingRigidity FlowAnalysis.DistributionAffine2D

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def includeTest {s t : Set E} (hst : s ⊆ t) : localTests s →ₗ[ℝ] localTests t where
  toFun φ := ⟨φ.val, φ.property.1, φ.property.2.trans hst⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem includeTest_coe {s t : Set E} (hst : s ⊆ t) (φ : localTests s) :
    (includeTest hst φ : SchwartzMap E ℝ) = (φ : SchwartzMap E ℝ) := rfl

@[simp] theorem includeTest_testDerivative {s t : Set E} (hst : s ⊆ t)
    (v : E) (φ : localTests s) :
    includeTest hst (testDerivative s v φ) = testDerivative t v (includeTest hst φ) := rfl

noncomputable def restrictFunctional {s t : Set E} (T : TestFunctional t) (hst : s ⊆ t) : TestFunctional s :=
  T.comp (includeTest hst)

@[simp] theorem restrictFunctional_apply {s t : Set E} (T : TestFunctional t)
    (hst : s ⊆ t) (φ : localTests s) :
    restrictFunctional T hst φ = T (includeTest hst φ) := rfl

theorem restrictFunctional_derivative {s t : Set E} (T : TestFunctional t)
    (hst : s ⊆ t) (v : E) :
    restrictFunctional (distributionDerivative v T) hst =
      distributionDerivative v (restrictFunctional T hst) := rfl

@[simp] theorem restrictFunctional_zero {s t : Set E} (hst : s ⊆ t) :
    restrictFunctional (0 : TestFunctional t) hst = 0 := rfl

end General

abbrev Plane := ℝ × ℝ

@[simp] theorem integralFunctional_includeTest {s t : Set Plane} (hst : s ⊆ t)
    (φ : localTests s) : integralFunctional t (includeTest hst φ) = integralFunctional s φ := rfl

theorem exists_normalized_local_test {O : Set Plane} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ ψ : localTests O, integralFunctional O ψ = 1 := by
  obtain ⟨ψ, hψ, _, hψone⟩ := FlowAnalysis.ZeroMeanTests.exists_normalized_test hO hne
  exact ⟨testOfSmoothCompact hψ.1 hψ.2.1 hψ.2.2, hψone⟩

/-- Constants representing one functional on two open patches must agree
whenever those patches overlap. The comparison uses an actual normalized test. -/
theorem constants_eq_on_overlap {O U V : Set Plane} (T : TestFunctional O)
    (hU : IsOpen U) (hV : IsOpen V) (hUO : U ⊆ O) (hVO : V ⊆ O)
    (hne : (U ∩ V).Nonempty) {k l : ℝ}
    (hk : restrictFunctional T hUO = k • integralFunctional U)
    (hl : restrictFunctional T hVO = l • integralFunctional V) : k = l := by
  obtain ⟨ψ, hψ⟩ := exists_normalized_local_test (hU.inter hV) hne
  have hx := LinearMap.congr_fun hk (includeTest inter_subset_left ψ)
  have hy := LinearMap.congr_fun hl (includeTest inter_subset_right ψ)
  simp only [restrictFunctional_apply, LinearMap.smul_apply, smul_eq_mul,
    integralFunctional_includeTest, hψ, mul_one] at hx hy
  have heq : includeTest hUO (includeTest inter_subset_left ψ) =
      includeTest hVO (includeTest inter_subset_right ψ) := rfl
  rw [heq] at hx
  exact hx.symm.trans hy

/-- Every point of an open planar set lies in an open rectangle contained
in that set. The chosen rectangle has strictly ordered endpoints. -/
theorem exists_rectangle_mem_subset {O : Set Plane} (hO : IsOpen O) {x : Plane}
    (hx : x ∈ O) :
    ∃ a b c d : ℝ, a < x.1 ∧ x.1 < b ∧ c < x.2 ∧ x.2 < d ∧
      Ioo a b ×ˢ Ioo c d ⊆ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hx
  refine ⟨x.1 - ε / 2, x.1 + ε / 2, x.2 - ε / 2, x.2 + ε / 2,
    by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro y hy
  apply hball
  change dist y x < ε
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  constructor <;> constructor <;> linarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2]

end FlowAnalysis.DistributionRestriction
