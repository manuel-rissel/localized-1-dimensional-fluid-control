module

public import Boundary.GraphBoundary
public import Boundary.Change
public import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.GraphBoundary

/-!
# Graph boundary regularity at every finite order

The linear coordinates in the implicit function argument are independent
of the differentiability order. The graph germ in one real coordinate is
smooth. After identifying the tangent line with the real axis, the finite
order criterion of PDEAtlas supplies the required open neighborhood.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Filter Spatial
open scoped Topology ContDiff

local notation "TangentLine" => EuclideanSpace ℝ (Fin 1)

theorem Domain.smooth_graph {Ω Γ : Set Plane} (h : Domain Ω Γ) (k : ℕ) :
    SobolevSpace.Boundary.HasContDiffGraphBoundary k (Spatial.region Ω) := by
  apply (SobolevSpace.Boundary.hasContDiffGraphBoundary_nat_iff k).mpr
  intro x hx
  change x ∈ frontier (vectorEquiv.toHomeomorph '' Ω) at hx
  rw [← vectorEquiv.toHomeomorph.image_frontier] at hx
  obtain ⟨z,hz,hx⟩ := hx
  change vectorEquiv z = x at hx
  subst x
  obtain ⟨ρ,hρ,hz',hn,hside⟩ := h.smooth z hz
  obtain ⟨A,f,hf,he,hg⟩ := Arc.linear_graph hρ hz' hn hside
  let r : TangentLine ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let e : Vec ≃L[ℝ] (TangentLine × ℝ) :=
    ((vectorEquiv.symm.trans A).trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans
      (r.symm.prodCongr (ContinuousLinearEquiv.neg ℝ))
  have h₁ (v : Vec) : r (e v).1 = (A (vectorEquiv.symm v)).2 := r.apply_symm_apply _
  have h₂ (v : Vec) : (e v).2 = -(A (vectorEquiv.symm v)).1 := rfl
  refine ⟨e,f ∘ r,?_,?_,?_⟩
  · have hd : ContDiffAt ℝ ∞ f (r (e (vectorEquiv z)).1) := by
      rw [h₁,vectorEquiv.symm_apply_apply]
      exact hf
    exact (hd.comp _ r.contDiff.contDiffAt).of_le (by simp)
  · rw [h₂,Function.comp_apply,h₁,vectorEquiv.symm_apply_apply]
    exact he
  · have ht : Tendsto vectorEquiv.symm (𝓝 (vectorEquiv z)) (𝓝 z) := by
      simpa only [vectorEquiv.symm_apply_apply] using
        (vectorEquiv.symm.continuous.tendsto (vectorEquiv z))
    filter_upwards [ht.eventually hg] with v hv
    rw [h₂,Function.comp_apply,h₁,← hv]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [vectorEquiv.symm_apply_apply]
    · exact fun hm => ⟨_,hm,vectorEquiv.apply_symm_apply _⟩

end LocalizedBoundary
