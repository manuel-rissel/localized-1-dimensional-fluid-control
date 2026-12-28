module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSolenoidalRetraction
public import FlowAnalysis.PhysicalDriftLipschitz
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-!
# Actual finite Fourier-Galerkin state spaces

The spaces below are finite-dimensional real subspaces of the genuine torus
L2 space. Their elements are real, solenoidal, and supported on a specified
finite symmetric set of actual integral Fourier coefficients. Each element
has one canonical smooth periodic physical representative. The Galerkin
projection is the actual L2 orthogonal projection onto this subspace.

No time evolution or solution existence is postulated in these definitions.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinSpace

open Set Filter MeasureTheory FourierLeray TorusFourier TorusReal TorusSobolev
open RealSmoothSobolev RealSobolevDensity RealSolenoidalRetraction
open scoped Topology ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

local instance torusL2T2 : T2Space TorusL2 := fourier.isometry.isEmbedding.t2Space

theorem fourier_real_smul (c : ℝ) (u : TorusL2) :
    fourier (c • u) = c • fourier u :=
  (fourier.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul c u

theorem leray_real_smul (c : ℝ) (u : TorusL2) : leray (c • u) = c • leray u :=
  (leray.restrictScalars ℝ).map_smul c u

/-- The finite real solenoidal Fourier subspace, retaining the mean mode. -/
def subspace (S : Finset Frequency) : Submodule ℝ TorusL2 where
  carrier := {u | IsReal u ∧ leray u = u ∧
    ∀ k, k ∉ symmetricSet S → fourier u k = 0}
  zero_mem' := by
    refine ⟨(isReal_iff_conjugate _).mpr ?_, by simp, ?_⟩
    · apply fourier.injective
      ext k i
      simp only [fourier_conjugate_component, map_zero, lp.coeFn_zero, Pi.zero_apply,
        PiLp.zero_apply, map_zero]
    · intro k _
      simp
  add_mem' := by
    intro u v hu hv
    refine ⟨(isReal_iff_conjugate _).mpr ?_, ?_, ?_⟩
    · rw [conjugate_add, (isReal_iff_conjugate _).mp hu.1,
        (isReal_iff_conjugate _).mp hv.1]
    · rw [map_add, hu.2.1, hv.2.1]
    · intro k hk
      simp only [map_add, lp.coeFn_add, Pi.add_apply, hu.2.2 k hk, hv.2.2 k hk, add_zero]
  smul_mem' := by
    intro c u hu
    refine ⟨(isReal_iff_conjugate _).mpr ?_, ?_, ?_⟩
    · rw [conjugate_real_smul, (isReal_iff_conjugate _).mp hu.1]
    · rw [leray_real_smul, hu.2.1]
    · intro k hk
      simp only [fourier_real_smul, lp.coeFn_smul, Pi.smul_apply, hu.2.2 k hk, smul_zero]

abbrev Space (S : Finset Frequency) := ↥(subspace S)

theorem isReal (S : Finset Frequency) (u : Space S) : IsReal u.val := u.property.1

theorem leray_fixed (S : Finset Frequency) (u : Space S) : leray u.val = u.val :=
  u.property.2.1

theorem coefficient_zero (S : Finset Frequency) (u : Space S)
    (k : Frequency) (hk : k ∉ symmetricSet S) : fourier u.val k = 0 :=
  u.property.2.2 k hk

/-- Restriction to the finitely many retained actual Fourier coefficients. -/
def coefficients (S : Finset Frequency) : Space S →ₗ[ℝ] (↥(symmetricSet S) → Coefficient) where
  toFun u k := fourier u.val k.val
  map_add' u v := by
    funext k
    change fourier (u.val + v.val) k.val = _
    simp only [map_add, lp.coeFn_add, Pi.add_apply]
  map_smul' c u := by
    funext k
    change fourier (c • u.val) k.val = _
    simp only [fourier_real_smul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]

theorem coefficients_injective (S : Finset Frequency) : Function.Injective (coefficients S) := by
  intro u v h
  apply Subtype.ext
  apply fourier.injective
  apply lp.ext
  funext k
  by_cases hk : k ∈ symmetricSet S
  · exact congrArg (fun a => a ⟨k, hk⟩) h
  · rw [coefficient_zero S u k hk, coefficient_zero S v k hk]

instance finiteDimensional (S : Finset Frequency) : FiniteDimensional ℝ (Space S) :=
  FiniteDimensional.of_injective (coefficients S) (coefficients_injective S)

instance t2Space (S : Finset Frequency) : T2Space (Space S) :=
  inferInstanceAs (T2Space ↥(subspace S))

instance completeSpace (S : Finset Frequency) : CompleteSpace (Space S) :=
  FiniteDimensional.complete ℝ (Space S)

/-- The actual Hilbert orthogonal Galerkin projection, not a new abstract
projection whose approximation or energy properties are assumed. -/
def project (S : Finset Frequency) : TorusL2 →L[ℝ] Space S :=
  (subspace S).orthogonalProjectionOnto

@[simp] theorem project_coe (S : Finset Frequency) (u : Space S) : project S u.val = u :=
  (subspace S).orthogonalProjectionOnto_mem_subspace_eq_self u

theorem project_norm_le (S : Finset Frequency) (u : TorusL2) : ‖project S u‖ ≤ ‖u‖ :=
  (subspace S).norm_orthogonalProjectionOnto_apply_le u

theorem inner_project (S : Finset Frequency) (u : TorusL2) (v : Space S) :
    inner ℝ (project S u) v = inner ℝ u v.val :=
  (subspace S).inner_orthogonalProjectionOnto_eq_of_mem_right v u

theorem truncate_eq (S : Finset Frequency) (u : Space S) :
    truncateL2 (symmetricSet S) u.val = u.val := by
  classical
  apply fourier.injective
  apply lp.ext
  funext k
  rw [truncateL2_fourier]
  by_cases hk : k ∈ symmetricSet S
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk, coefficient_zero S u k hk]

/-- Every finite Galerkin state belongs to every actual Sobolev order. -/
theorem hasOrder (S : Finset Frequency) (u : Space S) (s : ℝ) : HasOrder s u.val := by
  rw [← truncate_eq S u]
  exact truncateL2_hasOrder s (symmetricSet S) u.val

/-- One physical smooth periodic representative is used at every order. -/
def field (S : Finset Frequency) (u : Space S) : SmoothField := smoothApproximation S u.val

theorem realize_field (S : Finset Frequency) (u : Space S) (m : ℕ) :
    realize m (field S u) = (⟨u.val, hasOrder S u (m : ℝ)⟩ : Sobolev (m : ℝ)) := by
  rw [field, realize_smoothApproximation m S u.val (isReal S u)]
  apply Subtype.ext
  exact truncate_eq S u

@[simp] theorem field_underlying (S : Finset Frequency) (u : Space S) (m : ℕ) :
    (realize m (field S u)).val = u.val := by rw [realize_field]

theorem field_divergence (S : Finset Frequency) (u : Space S) (p : Plane) :
    PhysicalStress.divergence (field S u : Plane → Plane) p = 0 :=
  smoothApproximation_divergence S u.val (isReal S u) (leray_fixed S u) p

theorem field_add (S : Finset Frequency) (u v : Space S) :
    field S (u + v) = field S u + field S v := by
  apply realize_injective 0
  rw [map_add]
  apply Subtype.ext
  change (realize 0 (field S (u + v))).val =
    (realize 0 (field S u)).val + (realize 0 (field S v)).val
  simp only [field_underlying]
  rfl

theorem field_smul (S : Finset Frequency) (c : ℝ) (u : Space S) :
    field S (c • u) = c • field S u := by
  apply realize_injective 0
  rw [map_smul]
  apply Subtype.ext
  change (realize 0 (field S (c • u))).val = c • (realize 0 (field S u)).val
  simp only [field_underlying]
  rfl

def fieldLinear (S : Finset Frequency) : Space S →ₗ[ℝ] SmoothField where
  toFun := field S
  map_add' := field_add S
  map_smul' := field_smul S

/-- Finite Galerkin realization is continuous at every spatial order. -/
def realizeMap (S : Finset Frequency) (m : ℕ) : Space S →L[ℝ] Sobolev (m : ℝ) :=
  LinearMap.toContinuousLinearMap ((realize m).comp (fieldLinear S))

@[simp] theorem realizeMap_apply (S : Finset Frequency) (m : ℕ) (u : Space S) :
    realizeMap S m u = realize m (field S u) := rfl

theorem norm_realize_zero (S : Finset Frequency) (u : Space S) :
    ‖realize 0 (field S u)‖ = ‖u‖ := by
  rw [SobolevScale.norm_eq_underlying_of_order_zero (by norm_num), field_underlying]
  rfl

end FlowAnalysis.FourierGalerkinSpace
