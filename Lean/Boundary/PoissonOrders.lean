module

public import Boundary.AtlasSolution
public import Boundary.Change
public import PDE.Elliptic.Regularity.Boundary.GeometricAtlas
public import PDE.Elliptic.Regularity.Global.HigherOrder
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import PDE.Spaces.Sobolev.Calculus.Differentiation.UniformBoundaryData

/-!
# Global Sobolev regularity of the Poisson solution

At each order the coefficient matrix is the identity. Its multiplier gives the
Dirichlet form and its ellipticity constant is one. A single weak solution
therefore has representatives of every finite Sobolev order, even though the
boundary atlas used in the estimate may depend on the order.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.Spatial

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped Sobolev ENNReal

theorem poisson_orders_of_Hk {Ω : Set Plane} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ k : ℕ, SobolevSpace.Boundary.HasContDiffGraphBoundary k (region Ω))
    {k : ℕ} (G : W^{k,2}(region Ω)) (F : Lp ℝ 2 (volume.restrict (region Ω)))
    (he : ((G : WkpAmbientOn 2 k 2 (region Ω))
      (baseIndex 2 k) : DerivLp 2 2 (region Ω)) = F)
    (u : H¹₀(region Ω)) (hu : dirichletForm u = loadFunctional F) :
    ∃ W : W^{k + 2,2}(region Ω), baseRepresentative W =ᵐ[domainMeasure 2 (region Ω)]
      (fun x ↦ ⇑(((u : H¹(region Ω)) : WkpAmbientOn 2 1 2 (region Ω))
        (baseIndex 2 1) : DerivLp 2 2 (region Ω)) x) := by
  have op := region_open ho
  have bd := region_bounded hb
  obtain ⟨atlas, hchart, hsymm⟩ :=
    SobolevSpace.Boundary.exists_boundaryAtlases_of_forall_hasContDiffGraphBoundary
      (fun m _ => hg m) op bd k
  let A : Fin 2 → Fin 2 → W^{k + 1,∞}(region Ω) := fun i j ↦
    (ContDiffUpToBoundary.const (k := k+1) (scalarIdentityMatrix 1 i j)).toWkpSpaceOn op bd ∞
  have hA (i j : Fin 2) :
      ⇑((A i j : WkpAmbientOn 2 (k + 1) ∞ (region Ω))
        (baseIndex 2 (k + 1)) : DerivLp 2 ∞ (region Ω)) =ᵐ[domainMeasure 2 (region Ω)]
      fun _ ↦ scalarIdentityMatrix 1 i j :=
    (ContDiffUpToBoundary.const _).toWkpSpaceOn_base_ae op bd ∞
  refine exists_global_higherOrder_of_isWeakDivergenceSolution k atlas hchart hsymm
    A (fun _ ↦ scalarIdentityMatrix 1) hA (fun _ _ => contDiff_const) G u ?_ 1 zero_lt_one ?_
  · apply (isWeakSolution_iff_isWeakDivergenceSolution op _ _ _).mp
    intro v
    rw [multiplicationCoefficientOperator_eq_identity_of_ae _ hA,
      variableCoeffForm_identity,hu,he]
  · intro x _ ξ
    rw [principalEnergy_scalarIdentityMatrix]

theorem poisson_orders {Ω : Set Plane} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ k : ℕ, SobolevSpace.Boundary.HasContDiffGraphBoundary k (region Ω))
    (f : Vec → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (F : Lp ℝ 2 (volume.restrict (region Ω)))
    (hF : (⇑F : Vec → ℝ) =ᵐ[volume.restrict (region Ω)] f)
    (u : H¹₀(region Ω)) (hu : dirichletForm u = loadFunctional F) (k : ℕ) :
    ∃ W : W^{k + 2,2}(region Ω), baseRepresentative W =ᵐ[domainMeasure 2 (region Ω)]
      (fun x ↦ ⇑(((u : H¹(region Ω)) : WkpAmbientOn 2 1 2 (region Ω))
        (baseIndex 2 1) : DerivLp 2 2 (region Ω)) x) := by
  obtain ⟨G,hG⟩ := exists_HkSpaceOn_of_contDiff_of_isBounded (k := k) (region_bounded hb) f
    (hf.of_le (by exact_mod_cast le_top))
  exact poisson_orders_of_Hk ho hb hg G F (Lp.ext (hG.trans hF.symm)) u hu

end LocalizedBoundary.Spatial
