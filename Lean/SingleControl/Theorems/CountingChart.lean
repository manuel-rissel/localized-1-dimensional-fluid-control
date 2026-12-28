module

public import SingleControl.Theorems.CountingPeriodic
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # One global periodic scalar quotient for every family of chart disks -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis ControlFoundations Planar.TorusCriterion
open RealSmoothSobolev (realize)
open TorusSobolev (Sobolev)
open SmoothCurlSeparation (lifted)
open AdjointScalar (encode scalars)
open TorusStress (recoverL2 recover_test admissible)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)
local notation "H₀" => Sobolev ((0:ℕ):ℝ)
local notation "H₁" => Sobolev ((1:ℕ):ℝ)

variable {O : Set P} {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}

/-- Real scalar L² on the unit torus, represented by completion of smooth
periodic scalars in their actual L² norm in the first component. -/
def periodicL2 : Submodule ℝ H₀ :=
  ((realize 0).comp encode).range.topologicalClosure

local instance : CompleteSpace periodicL2 := by
  let : CompleteSpace H₀ := TorusSobolev.completeSpace_of_nonneg (Nat.cast_nonneg (0:ℕ))
  exact ((realize 0).comp encode).range.isClosed_topologicalClosure.completeSpace_coe

/-- The Fourier Biot–Savart operator on that closed scalar subspace. -/
def inverseCurl : periodicL2 →L[ℝ] H₁ :=
  ((SmoothVorticity.biotNat 0).restrictScalars ℝ).comp periodicL2.subtypeL

/-- The periodic space M from the manuscript, for either topology. -/
def periodicVorticities (hm : m ≤ 1) (E : Submodule ℝ (Sobolev (m:ℝ))) :=
  (lifted E hm).comap inverseCurl.toLinearMap

/-- Compactly supported tests are extended by zero and periodized. -/
def extendTest (ho : Flat O) : TestSpace O →L[ℝ] periodicL2 :=
  (((realize 0).comp (encode.comp (periodicTest O))).codRestrict periodicL2
    (fun q => ((realize 0).comp encode).range.le_topologicalClosure ⟨periodicTest O q,rfl⟩)
    ).mkContinuous 1 (fun q => by
      rw [one_mul]
      exact (ho.periodic_isometry q).le)

def extendChart (ho : Flat O) : Scalar O →L[ℝ] periodicL2 :=
  (extendTest ho).extend (TestSpace O).subtypeL

theorem extendChart_test (ho : Flat O) (q : TestSpace O) :
    extendChart ho q.val = extendTest ho q :=
  (extendTest ho).extend_eq (testSpace_dense ho.isOpen)
    isUniformEmbedding_subtype_val.isUniformInducing q

theorem extendChart_norm (ho : Flat O) (f : Scalar O) : ‖extendChart ho f‖ = ‖f‖ := by
  refine (testSpace_dense ho.isOpen).induction_on f
    (isClosed_eq (extendChart ho).continuous.norm continuous_norm) ?_
  intro q
  change ‖extendChart ho q.val‖ = ‖q.val‖
  rw [extendChart_test]
  exact ho.periodic_isometry q

/-- Periodization followed by global inverse curl agrees with the chart
reconstruction on all L² classes, by density of smooth tests. -/
theorem inverseCurl_extendChart (ho : Flat O) (f : Scalar O) :
    inverseCurl (extendChart ho f) = recoverL2 ho f := by
  refine (testSpace_dense ho.isOpen).induction_on f
    (isClosed_eq (inverseCurl.continuous.comp (extendChart ho).continuous)
      (recoverL2 ho).continuous) ?_
  intro q
  change inverseCurl (extendChart ho q.val) = recoverL2 ho q.val
  rw [extendChart_test,recover_test]
  exact (RealBiotSavart.realize_field 0 (encode (periodicTest O q))).symm

theorem member_extendChart (ho : Flat O) (hm : m ≤ 1) (f : Scalar O) :
    extendChart ho f ∈ periodicVorticities hm E ↔ f ∈ admissible ho hm E := by
  rw [periodicVorticities,admissible,Submodule.mem_comap,Submodule.mem_comap,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.coe_coe,inverseCurl_extendChart]

/-- The chart quotient embeds in the single global scalar quotient. -/
theorem chart_rank (ho : Flat O) (hm : m ≤ 1)
    [Module.Finite ℝ (periodicL2 ⧸ periodicVorticities hm E)] :
    Module.Finite ℝ (Scalar O ⧸ admissible ho hm E) ∧
      Module.finrank ℝ (Scalar O ⧸ admissible ho hm E) ≤
        Module.finrank ℝ (periodicL2 ⧸ periodicVorticities hm E) := by
  let M := periodicVorticities hm E
  let L := M.mkQ.comp (extendChart ho).toLinearMap
  have he : admissible ho hm E = LinearMap.ker L := by
    ext f
    rw [LinearMap.mem_ker]
    change f ∈ admissible ho hm E ↔ M.mkQ (extendChart ho f) = 0
    rw [← LinearMap.mem_ker,M.ker_mkQ]
    exact (member_extendChart ho hm f).symm
  rw [he]
  refine ⟨Module.Finite.of_surjective L.quotKerEquivRange.symm.toLinearMap
    L.quotKerEquivRange.symm.surjective,?_⟩
  rw [L.quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_le _

end SingleControl.Counting
