module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DistributionRestriction
public import FlowAnalysis.TestLocalization

@[expose] public section

/-!
# Distributional affine rigidity on connected open planar domains

Rectangle representations are obtained from the proved compact-divergence
construction. Their constants agree on overlaps, hence define a locally
constant function on the original domain. Connectedness makes this one
global constant. An actual finite smooth partition of each compact test
then upgrades the local identities to an identity of the original
functional on all tests. The zero-Hessian-to-affine result follows by
subtracting actual coordinate integral functionals.

All test restrictions, normalized overlap tests, finite partitions and
affine coefficients are constructed or proved here and in the imported
modules. No gluing principle is assumed as a hypothesis.
-/

open Set MeasureTheory
open scoped Topology

namespace FlowAnalysis.DistributionConnected

open FlowAnalysis.KillingRigidity FlowAnalysis.DistributionAffine2D
open FlowAnalysis.DistributionRestriction

abbrev Plane := ℝ × ℝ

theorem exists_constant_patch {O : Set Plane} (hO : IsOpen O) (T : TestFunctional O)
    (hTx : distributionDerivative (1, 0) T = 0)
    (hTy : distributionDerivative (0, 1) T = 0) {x : Plane} (hx : x ∈ O) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧
      ∃ hUO : U ⊆ O, ∃ k : ℝ, restrictFunctional T hUO = k • integralFunctional U := by
  obtain ⟨a, b, c, d, hax, hxb, hcx, hxd, hsub⟩ := exists_rectangle_mem_subset hO hx
  have hUx : distributionDerivative (1, 0) (restrictFunctional T hsub) = 0 := by
    rw [← restrictFunctional_derivative, hTx, restrictFunctional_zero]
  have hUy : distributionDerivative (0, 1) (restrictFunctional T hsub) = 0 := by
    rw [← restrictFunctional_derivative, hTy, restrictFunctional_zero]
  obtain ⟨k, hk⟩ := (FlowAnalysis.DistributionAffine2D.gradient_eq_zero_iff_constant
    (hax.trans hxb) (hcx.trans hxd) (restrictFunctional T hsub)).mp ⟨hUx, hUy⟩
  exact ⟨Ioo a b ×ˢ Ioo c d, isOpen_Ioo.prod isOpen_Ioo,
    ⟨⟨hax, hxb⟩, ⟨hcx, hxd⟩⟩, hsub, k, hk⟩

set_option maxHeartbeats 800000 in
/-- The actual distributional constant theorem on any nonempty connected
open planar set. Local representation and finite-test gluing are proved. -/
theorem gradient_eq_zero_iff_constant {O : Set Plane} (hO : IsOpen O)
    (hconn : IsPreconnected O) (hne : O.Nonempty) (T : TestFunctional O) :
    (distributionDerivative (1, 0) T = 0 ∧ distributionDerivative (0, 1) T = 0) ↔
      ∃ k : ℝ, T = k • integralFunctional O := by
  classical
  constructor
  · rintro ⟨hTx, hTy⟩
    choose U hUopen hxU hUO k hk using
      (fun x : O => exists_constant_patch hO T hTx hTy x.property)
    have hklocal : IsLocallyConstant k := by
      apply (IsLocallyConstant.iff_exists_open k).mpr
      intro x
      refine ⟨Subtype.val ⁻¹' U x, (hUopen x).preimage continuous_subtype_val, hxU x, ?_⟩
      intro y hy
      exact constants_eq_on_overlap T (hUopen y) (hUopen x) (hUO y) (hUO x)
        ⟨y.val, hxU y, hy⟩ (hk y) (hk x)
    let : PreconnectedSpace O := Subtype.preconnectedSpace hconn
    obtain ⟨x₀, hx₀⟩ := hne
    let k₀ := k ⟨x₀, hx₀⟩
    have hcoeff : ∀ x, k x = k₀ := fun x =>
      hklocal.apply_eq_of_preconnectedSpace x ⟨x₀, hx₀⟩
    refine ⟨k₀, ?_⟩
    ext φ
    change T φ = k₀ * integralFunctional O φ
    have hcover : tsupport (φ : SchwartzMap Plane ℝ) ⊆ ⋃ x : O, U x := by
      intro p hp
      exact mem_iUnion_of_mem ⟨p, φ.property.2 hp⟩ (hxU ⟨p, φ.property.2 hp⟩)
    obtain ⟨S, ψ, hψ, hpartition⟩ := FlowAnalysis.TestLocalization.exists_finite_test_partition
      ((φ : SchwartzMap Plane ℝ).smooth ⊤) φ.property.1 U hUopen hcover
    let P : O → localTests O := fun x => testOfSmoothCompact (hψ x).1 (hψ x).2.1
      ((hψ x).2.2.1.trans φ.property.2)
    have hpiece : ∀ x, T (P x) = k₀ * integralFunctional O (P x) := by
      intro x
      let Q : localTests (U x) := testOfSmoothCompact (hψ x).1 (hψ x).2.1 (hψ x).2.2.2
      have h := LinearMap.congr_fun (hk x) Q
      have hPQ : includeTest (hUO x) Q = P x := rfl
      simp only [restrictFunctional_apply, LinearMap.smul_apply, smul_eq_mul] at h
      rw [hPQ, hcoeff x] at h
      exact h
    have hsum : φ = ∑ x ∈ S, P x := by
      apply Subtype.ext
      ext p
      rw [Submodule.coe_sum]
      simpa only [sum_apply, P, testOfSmoothCompact_apply] using congrFun hpartition p
    rw [hsum, map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => hpiece x)
  · rintro ⟨k, rfl⟩
    constructor <;>
      rw [distributionDerivative_smul, distributionDerivative_integralFunctional, smul_zero]

/-- A distribution with zero Hessian on any nonempty connected open planar
set is integration against an actual affine function. -/
theorem hessian_eq_zero_iff_affine {O : Set Plane} (hO : IsOpen O)
    (hconn : IsPreconnected O) (hne : O.Nonempty) (T : TestFunctional O) :
    (∀ i j : Fin 2, distributionDerivative (coordinateDirection i)
      (distributionDerivative (coordinateDirection j) T) = 0) ↔
      ∃ α β γ : ℝ, T = α • integralFunctional O + β • xFunctional O + γ • yFunctional O := by
  constructor
  · intro hT
    obtain ⟨β, hβ⟩ := (gradient_eq_zero_iff_constant hO hconn hne
      (distributionDerivative (1, 0) T)).mp ⟨hT 0 0, hT 1 0⟩
    obtain ⟨γ, hγ⟩ := (gradient_eq_zero_iff_constant hO hconn hne
      (distributionDerivative (0, 1) T)).mp ⟨hT 0 1, hT 1 1⟩
    let U := T + (-β) • xFunctional O + (-γ) • yFunctional O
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
    obtain ⟨α, hα⟩ := (gradient_eq_zero_iff_constant hO hconn hne U).mp ⟨hUx, hUy⟩
    refine ⟨α, β, γ, ?_⟩
    dsimp [U] at hα
    calc
      T = (T + (-β) • xFunctional O + (-γ) • yFunctional O) +
          β • xFunctional O + γ • yFunctional O := by module
      _ = _ := by rw [hα]
  · rintro ⟨α, β, γ, rfl⟩ i j
    rw [derivative_affine, distributionDerivative_smul,
      distributionDerivative_integralFunctional, smul_zero]

theorem affine_integral_representation {O : Set Plane} (hO : IsOpen O)
    (hconn : IsPreconnected O) (hne : O.Nonempty) (T : TestFunctional O)
    (hT : ∀ i j : Fin 2, distributionDerivative (coordinateDirection i)
      (distributionDerivative (coordinateDirection j) T) = 0) :
    ∃ α β γ : ℝ, ∀ φ : localTests O,
      T φ = ∫ p, (α + β * p.1 + γ * p.2) * (φ : SchwartzMap Plane ℝ) p := by
  obtain ⟨α, β, γ, h⟩ := (hessian_eq_zero_iff_affine hO hconn hne T).mp hT
  refine ⟨α, β, γ, fun φ => ?_⟩
  rw [h]
  exact affine_functional_apply O α β γ φ

end FlowAnalysis.DistributionConnected
