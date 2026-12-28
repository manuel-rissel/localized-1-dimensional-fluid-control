module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Finite localization of actual smooth compact tests

A genuine smooth partition of unity subordinate to an open cover is
multiplied by the given test. Local finiteness and compactness show that only
finitely many resulting pieces can be nonzero. Each piece remains smooth
and compactly supported, both inside its assigned open set and inside the
original test's support. Their finite sum is exactly the original function.
-/

open Set
open scoped Topology Manifold

namespace FlowAnalysis.TestLocalization

abbrev Plane := ℝ × ℝ

/-- Every actual smooth compact test has a finite decomposition subordinate
to an arbitrary open cover of its closed support. No partition or localized
decomposition is an input. -/
theorem exists_finite_test_partition {ι : Type*} {φ : Plane → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (U : ι → Set Plane) (hU : ∀ i, IsOpen (U i))
    (hcover : tsupport φ ⊆ ⋃ i, U i) :
    ∃ S : Finset ι, ∃ ψ : ι → Plane → ℝ,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ tsupport φ ∧ tsupport (ψ i) ⊆ U i) ∧
      φ = (fun p => ∑ i ∈ S, ψ i p) := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Plane)) (isClosed_tsupport φ) U hU hcover
  let A : Set ι := {i | (Function.support (ρ i) ∩ tsupport φ).Nonempty}
  have hA : A.Finite := ρ.locallyFinite.finite_nonempty_inter_compact hc
  let S : Finset ι := hA.toFinset
  refine ⟨S, fun i p => φ p * ρ i p, ?_, ?_⟩
  · intro i
    exact ⟨hφ.mul (ρ i).contMDiff.contDiff, hc.mul_right,
      tsupport_mul_subset_left, tsupport_mul_subset_right.trans (hρ i)⟩
  · funext p
    by_cases hz : φ p = 0
    · simp [hz]
    have hp : p ∈ tsupport φ := subset_tsupport φ hz
    have hsub : Function.support (fun i => ρ i p) ⊆ (S : Set ι) := by
      intro i hi
      exact hA.mem_toFinset.mpr ⟨p, hi, hp⟩
    have hsum : (∑ i ∈ S, ρ i p) = 1 := by
      rw [← finsum_eq_sum_of_support_subset _ hsub]
      exact ρ.sum_eq_one hp
    rw [← Finset.mul_sum, hsum, mul_one]

end FlowAnalysis.TestLocalization
