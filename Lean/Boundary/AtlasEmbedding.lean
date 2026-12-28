module

public import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.GraphConstruction
public import PDE.Spaces.Sobolev.Compactness.RellichKondrachov.Subcritical.CompactEmbedding

/-!
# The planar endpoint Sobolev estimate

At exponent one in two dimensions the Sobolev conjugate is two.
PDEAtlas proves boundedness of the inclusion up to the endpoint by the
closed graph theorem. Its operator norm supplies the constant.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary

open MeasureTheory SobolevSpace SobolevSpace.Boundary SobolevSpace.GraphSpace
open scoped Sobolev ENNReal

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

private theorem atlas_inclusion [C1ExtensionAtlas 2 Ω]
    {p q : NNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : (p : ℝ) < (2 : ℕ)) (hq : q ≤ Inequalities.pStar 2 p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : W^{1,(p : ℝ≥0∞)}(Ω),
      MemLp (baseRepresentative U) (q : ℝ≥0∞) (volume.restrict Ω) ∧
      (eLpNorm (baseRepresentative U) (q : ℝ≥0∞) (volume.restrict Ω)).toReal ≤ C * ‖U‖ := by
  let j := RellichKondrachov.inclusion (Ω := Ω) hp hq
  refine ⟨‖j‖,j.opNorm_nonneg,?_⟩
  intro U
  have he : ⇑(j U) =ᵐ[volume.restrict Ω] baseRepresentative U :=
    RellichKondrachov.inclusion_apply_ae hp hq U
  refine ⟨(Lp.memLp (j U)).ae_eq he,?_⟩
  rw [← eLpNorm_congr_ae he,← Lp.norm_def]
  exact j.le_opNorm U

theorem atlas_embedding (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : HasContDiffGraphBoundary 2 Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : W^{1,1}(Ω), MemLp (baseRepresentative U) 2 (volume.restrict Ω) ∧
      (eLpNorm (baseRepresentative U) 2 (volume.restrict Ω)).toReal ≤ C * ‖U‖ := by
  obtain ⟨atlas,_,_⟩ := hg.exists_c1ExtensionAtlas (by norm_num) ho hb
  have hp : ((1 : NNReal) : ℝ) < (2 : ℕ) := by norm_num
  have hq : (2 : NNReal) ≤ Inequalities.pStar 2 1 := by
    rw [← NNReal.coe_le_coe,Inequalities.pStar_coe (by norm_num) hp]
    norm_num
  simpa using atlas_inclusion (Ω := Ω) hp hq

end LocalizedBoundary
