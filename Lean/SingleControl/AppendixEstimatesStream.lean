module
public import SingleControl.AppendixEstimatesNegative
public import SingleControl.QuadraticPotential

/-! The Dirichlet stream function of a bounded load in a thin strip. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {Ω Γ : Set Plane}
local notation "ν" => volume.restrict Ω

local instance : CompleteSpace (gradientSpace Ω) :=
  (show IsClosed (gradientSpace Ω : Set (H Ω)) from
    (testGrad Ω).range.isClosed_topologicalClosure).completeSpace_coe

def stream (dom : Domain Ω Γ) : Scalar Ω →L[ℝ] Scalar Ω :=
  (triple dom).inclusion.comp ((grad Ω).comp (triple dom).pivotToDual)

theorem weak_stream (dom : Domain Ω Γ) (f : Scalar Ω) :
    WeakPoisson f (stream dom f) (grad Ω ((triple dom).pivotToDual f)).val := by
  let L := (triple dom).pivotToDual f
  obtain ⟨ψ,hψ,he⟩ := dirichlet dom L
  refine ⟨graph dom _,fun v => ?_⟩
  let r := completed (testGrad Ω) v
  have hv : (triple dom).inclusion r = v.val := (embedding dom).choose_spec.2.2 r
    |>.value_unique ⟨fun _ => v,tendsto_const_nhds,tendsto_const_nhds⟩
  rw [real_inner_comm,← hv]
  apply (he r).trans
  exact congrArg Neg.neg (real_inner_comm _ f)

open scoped ContDiff in
theorem smooth_load (dom : Domain Ω Γ)
    {z : Scalar Ω} {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (he : ⇑z =ᵐ[ν] f) :
    ∃ u : Plane → ℝ, ContDiff ℝ ∞ u ∧ (∀ x ∈ frontier Ω, u x = 0) ∧
      (∀ x ∈ Ω, planarLap u x = f x) ∧ ⇑(stream dom z) =ᵐ[ν] u := by
  have hw := weak_stream dom z
  obtain ⟨p,hc,hi,hp⟩ := dom.poisson_family hw hf he
  obtain ⟨u,hu,hu'⟩ := global_of_local dom.isOpen hi (dom.local_smooth_extension p hc)
  have hv : ⇑(stream dom z) =ᵐ[ν] u :=
    hp.trans ((ae_restrict_mem dom.isOpen.measurableSet).mono fun _ hx => hu'.symm hx)
  obtain ⟨hg,hlap⟩ := hw.classical dom.isOpen dom.bounded hu hv hf.continuous he
  exact ⟨u,hu,dom.wall_value hw.graph.zeroTrace hu hv hg,hlap,hv⟩

end SingleControl.AppendixEstimates.Wall
