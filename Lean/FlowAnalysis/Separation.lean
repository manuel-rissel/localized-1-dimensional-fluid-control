module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The Hahn--Banach step in local universality

The separation theorem used here is Mathlib's proved geometric Hahn--Banach
separation theorem.  Closedness, submodule structure, continuous linear
functionals, and closure are the genuine library objects.

This module verifies the functional-analytic separation step. The subsequent
DistributionVortex and LocalUniversality modules derive the annihilator
hypothesis from the actual symmetric stresses and seed vortex: a separating
functional pulls back to the algebraic dual of genuine local tests, where the
proved Killing representation and positive angular moment apply. Thus a
separate representation of Sobolev duals by distributions is not required by
that route. LocalTorusForcing supplies a concrete projected torus L² force map.
-/

namespace FlowAnalysis
namespace Separation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Hahn--Banach produces a continuous functional annihilating a closed
submodule and not annihilating a point outside it.  The annihilation property is
derived from the submodule's invariance under arbitrary real rescaling. -/
theorem exists_annihilator_of_not_mem (M : Submodule ℝ E)
    (hM : IsClosed (M : Set E)) (x : E) (hx : x ∉ M) :
    ∃ ℓ : E →L[ℝ] ℝ, (∀ y ∈ M, ℓ y = 0) ∧ ℓ x ≠ 0 := by
  obtain ⟨ℓ, a, hupper, hsep⟩ :=
    geometric_hahn_banach_closed_point M.convex hM hx
  have hzero : ∀ y ∈ M, ℓ y = 0 := by
    intro y hy
    by_contra hne
    have hscaled := hupper (((a + 1) / ℓ y) • y) (M.smul_mem _ hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hscaled
    linarith
  have ha : 0 < a := by
    simpa only [map_zero] using hupper 0 M.zero_mem
  exact ⟨ℓ, hzero, ne_of_gt (lt_trans ha hsep)⟩

/-- A closed real submodule is determined by its continuous annihilator. -/
theorem mem_iff_all_annihilators_vanish (M : Submodule ℝ E)
    (hM : IsClosed (M : Set E)) (x : E) :
    x ∈ M ↔ ∀ ℓ : E →L[ℝ] ℝ, (∀ y ∈ M, ℓ y = 0) → ℓ x = 0 := by
  constructor
  · intro hx ℓ hℓ
    exact hℓ x hx
  · intro hann
    by_contra hx
    obtain ⟨ℓ, hℓ, hnonzero⟩ := exists_annihilator_of_not_mem M hM x hx
    exact hnonzero (hann ℓ hℓ)

/-- If every annihilator of a closed submodule kills a projected family, that
entire projected family lies in the submodule.  No idempotence of P is needed
for this inference; in the application P is the Leray projection. -/
theorem projected_family_subset (M : Submodule ℝ E)
    (hM : IsClosed (M : Set E)) (P : E →L[ℝ] E) (S : Set E)
    (hann : ∀ ℓ : E →L[ℝ] ℝ, (∀ y ∈ M, ℓ y = 0) →
      ∀ f ∈ S, ℓ (P f) = 0) :
    P '' S ⊆ (M : Set E) := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := hx
  apply (mem_iff_all_annihilators_vanish M hM (P f)).mpr
  intro ℓ hℓ
  exact hann ℓ hℓ f hf

/-- This is the precise last implication in local zero-integral universality:
if every annihilator acts on projected local forces only through their total
momentum, then projected local forces of zero momentum belong to M.

The representation hypothesis corresponds to the separate proof
that the annihilating distribution is constant on the control ball. -/
theorem zero_momentum_projected_mem
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : Submodule ℝ E) (hM : IsClosed (M : Set E))
    (P : E →L[ℝ] E) (I : E →L[ℝ] F) (S : Set E)
    (hrepresentation : ∀ ℓ : E →L[ℝ] ℝ, (∀ y ∈ M, ℓ y = 0) →
      ∃ c : F →L[ℝ] ℝ, ∀ f ∈ S, ℓ (P f) = c (I f))
    (f : E) (hf : f ∈ S) (hmean : I f = 0) :
    P f ∈ M := by
  apply (mem_iff_all_annihilators_vanish M hM (P f)).mpr
  intro ℓ hℓ
  obtain ⟨c, hc⟩ := hrepresentation ℓ hℓ
  rw [hc f hf, hmean, map_zero]

/-- Once a set of generators lies in a closed submodule, all its limits do too.
This is the density-extension step, with the actual topological closure. -/
theorem closure_generators_subset (M : Submodule ℝ E)
    (hM : IsClosed (M : Set E)) (S : Set E) (hSM : S ⊆ (M : Set E)) :
    closure S ⊆ (M : Set E) :=
  closure_minimal hSM hM

/-- An identified dense family suffices to identify the whole closed submodule.
In the application, N is the zero-momentum subspace and S is its smooth part. -/
theorem eq_of_dense_generators (M N : Submodule ℝ E)
    (hM : IsClosed (M : Set E)) (S : Set E)
    (hSM : S ⊆ (M : Set E)) (hdense : closure S = (N : Set E))
    (hMN : M ≤ N) : M = N := by
  apply le_antisymm hMN
  intro x hx
  apply closure_generators_subset M hM S hSM
  rw [hdense]
  exact hx

end Separation
end FlowAnalysis
