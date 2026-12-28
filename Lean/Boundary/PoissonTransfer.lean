module
public import Boundary.AtlasValue
public import Boundary.PoissonOrders
public import Boundary.InfiniteOrder
public import Boundary.SmoothGraph

/-!
# Arbitrary Sobolev order of the scalar solution

The sign of the load changes on passing from Δ to the positive Dirichlet
operator. Uniqueness identifies the same weak solution at every order
in the two coordinate systems.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open MeasureTheory Set Spatial SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ContDiff

variable {Ω Γ : Set Plane}

theorem Domain.poisson_all_orders (h : Domain Ω Γ)
    {w ψ : Scalar Ω} {G : H Ω} (hw : WeakPoisson w ψ G)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (he : ⇑w =ᵐ[volume.restrict Ω] f) :
    ∃ v : Vec → ℝ, AllOrders Ω v ∧ ⇑ψ =ᵐ[volume.restrict Ω] (v ∘ vectorEquiv) := by
  let F := euclidLoad h.isOpen w
  obtain ⟨u,hu⟩ := atlas_solution (region_open h.isOpen) (region_bounded h.bounded) F
  have hF : ⇑F =ᵐ[volume.restrict (region Ω)] -(f ∘ vectorEquiv.symm) := by
    have heq : (F ∘ vectorEquiv) =ᵐ[volume.restrict Ω] (-f) := by
      filter_upwards [euclidLoad_ae h.isOpen w,he] with x hx he'
      exact hx.trans (congrArg Neg.neg he')
    have hv := (inverse_volume h.isOpen).quasiMeasurePreserving.ae_eq_comp heq
    filter_upwards [hv] with y hy
    simpa only [Function.comp_apply,vectorEquiv.apply_symm_apply,Pi.neg_apply,F] using hy
  refine ⟨⇑(baseCoordCLM u),?_,atlas_value h.isOpen hw hu⟩
  intro k
  exact poisson_orders h.isOpen h.bounded h.smooth_graph _
    (hf.comp vectorEquiv.symm.contDiff).neg F hF u hu k

end LocalizedBoundary
