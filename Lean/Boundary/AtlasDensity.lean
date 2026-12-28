module

public import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.GraphConstruction
public import PDE.Spaces.Sobolev.Extension.C1.Assembly.Operator
public import PDE.Spaces.Sobolev.GraphSpace.Representatives.FirstOrder
public import PDE.Spaces.Sobolev.Variational.Spaces.ZeroBoundaryCoordinates

/-!
# Approximation of a weak potential by ambient test functions

The PDEAtlas extension operator for a bounded C¹ graph domain supplies
smooth approximants supported in the ambient space. Their supports are
allowed to meet the boundary. This is needed for the zero normal trace
test, which uses the gradient of an unrestricted potential.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary

open MeasureTheory Filter SobolevSpace SobolevSpace.Boundary SobolevSpace.GraphSpace
open scoped Sobolev Topology

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

theorem atlas_density (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : HasContDiffGraphBoundary 2 Ω)
    (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hp : MemLp p 2 (volume.restrict Ω)) (hF : MemLp F 2 (volume.restrict Ω))
    (hd : ∀ j, HasWeakDerivativeOn Ω [j] p (fun x => F x j))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) q ∧ HasCompactSupport q ∧
      eLpNorm (fun x => (WithLp.toLp 2 (fun i : Fin 2 =>
        fderiv ℝ q x (EuclideanSpace.single i 1)) : EuclideanSpace ℝ (Fin 2)) - F x)
        2 (volume.restrict Ω) < ENNReal.ofReal ε := by
  obtain ⟨atlas,_,_⟩ := hg.exists_c1ExtensionAtlas (by norm_num) ho hb
  obtain ⟨U,_,hU⟩ := exists_of_weakGradient hp hF hd
  obtain ⟨q,hq,hk,ht⟩ := SobolevSpace.Extension.C1.approximation_W1pSpaceOn
    (hΩ := atlas) (by norm_num) U
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨q m,hq m,hk m,?_⟩
  let v : H¹(Ω) := mkWkpSpaceOnOfContDiff (q m) (hq m) (hk m)
  have hv : ‖∇ v - ∇ U‖ < ε := by
    rw [← map_sub]
    exact (norm_wkpGradientCLM_apply_le (v-U)).trans_lt hm
  have hr (i : Fin 2) : ⇑(v.val (singleDerivIndex 2 i)) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ (q m) x (EuclideanSpace.single i 1)) := by
    have h := mkWkpSpaceOnOfContDiff_apply_ae (Ω := Ω) (p := 2) (q m)
      (hq m) (hk m) (singleDerivIndex 2 i)
    rw [singleDerivIndex_toList] at h
    exact h
  have he : ⇑(∇ v - ∇ U) =ᵐ[volume.restrict Ω] fun x =>
      (WithLp.toLp 2 (fun i : Fin 2 => fderiv ℝ (q m) x (EuclideanSpace.single i 1)) :
        EuclideanSpace ℝ (Fin 2)) - F x := by
    filter_upwards [Lp.coeFn_sub (∇ v) (∇ U),wkpGradientCLM_apply_ae v,
      eventually_all.mpr hr,hU] with x hx hg' hr' hU'
    rw [hx,Pi.sub_apply,hU']
    exact congrArg (fun y => y - F x) (PiLp.ext (fun i => (hg' i).trans (hr' i)))
  rw [← eLpNorm_congr_ae he,← ENNReal.ofReal_toReal (Lp.memLp (∇ v - ∇ U)).eLpNorm_ne_top,
    ← Lp.norm_def, ENNReal.ofReal_lt_ofReal_iff hε]
  exact hv

end LocalizedBoundary
