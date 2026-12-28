module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Admissible
public import Planar.InteriorProof.PropPhysical
import Mathlib.MeasureTheory.Function.Holder

/-!
# Constant paths from the physical vorticity generator

Multiplication by the derivative of the background vorticity is bounded
from velocity L² to scalar L². Composing with inverse curl gives the
correction in the linearized equation. The transport formula and this correction determine
both the mixed term in (4.8) and the weakly harmonic adjoint response.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Tests
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ D : Set Plane} {dom : Domain Ω Γ} {R : Returns.Rule (X Ω)}

/-- The two parts of the generator on smooth compactly supported vorticities. -/
structure PhysicalPath (R : Returns.Rule (X Ω)) (u : tests dom D) where
  m : InteriorMotion Ω D
  orbit : ∀ t : ℝ, R u.val u.val (B u u) (liftEvolution dom m.ev t)
  tangent : ∀ x ∈ Ω, m.Tangent x (field u x)
  transport : ∀ f ∈ patchTests Ω Ω, ∀ v, Represents f v →
    ⇑(m.ev.transport f) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ v x (field u x)
  correction : ∀ f ∈ patchTests Ω Ω,
    ⇑(m.ev.correction f) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ (planarLap (stream u)) x
      (vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective f) x))

def PhysicalPaths (dom : Domain Ω Γ) (D : Set Plane) (R : Returns.Rule (X Ω)) : Prop :=
  ∀ u : tests dom D, Nonempty (PhysicalPath R u)

/-- The correction operator on the entire scalar L² space, with the actual
velocity obtained by inversion of curl. -/
theorem correction_operator (dom : Domain Ω Γ) {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) :
    ∃ C : Scalar Ω →L[ℝ] Scalar Ω, ∀ f : Scalar Ω,
      ⇑(C f) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ q x
        (vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective f) x)) := by
  let F (x : Plane) : Vec →L[ℝ] ℝ :=
    (fderiv ℝ q x).comp vectorEquiv.symm.toContinuousLinearMap
  have hF : Continuous F := (hq.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨K,hK⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn hF.continuousOn
  have hm : MemLp F ⊤ (volume.restrict Ω) := by
    apply memLp_top_of_bound hF.aestronglyMeasurable K
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx using hK x (subset_closure hx)
  let L := ContinuousLinearMap.id ℝ (Vec →L[ℝ] ℝ)
  let P := (val Ω).comp (reconstruction dom.curl_bijective).toContinuousLinearMap
  refine ⟨(L.holderL (volume.restrict Ω) ⊤ 2 2 (hm.toLp F)).comp P,fun f => ?_⟩
  filter_upwards [L.coeFn_holder (r := 2) (hm.toLp F) (P f),hm.coeFn_toLp] with x hx he
  exact hx.trans (by rw [he]; rfl)

namespace PhysicalPath
variable {u : tests dom D} (a : PhysicalPath R u)

theorem mixed (v : tests dom D) :
    a.m.ev.transport (curl Ω v.val) + a.m.ev.correction (curl Ω v.val) =
      scalarB u v + scalarB v u := by
  have hm : curl Ω v.val ∈ patchTests Ω Ω := ⟨_,represents v,(represents v).2.2.1⟩
  apply congrArg₂ (· + ·)
  · apply Lp.ext
    exact (a.transport _ hm _ (represents v)).trans (scalarB_ae u v).symm
  · apply Lp.ext
    refine (a.correction _ hm).trans (EventuallyEq.trans ?_ (scalarB_ae v u).symm)
    filter_upwards [velocity_ae v,ae_restrict_mem dom.isOpen.measurableSet] with x hv hx
    have he : planarLap (stream u) =ᶠ[𝓝 x] ζ u := by
      filter_upwards [dom.isOpen.mem_nhds hx] with y hy using laplacian u y hy
    rw [reconstruction_curl,hv,he.fderiv_eq,advect,field_eq]

theorem analytic : a.m.ev.AnalyticResponse := by
  obtain ⟨C,hC⟩ := correction_operator dom (planarLap_smooth (smooth u))
  exact a.m.ev.analyticResponse_physical dom (smooth u) a.transport C
    (fun f hf => Lp.ext ((a.correction f hf).trans (hC f).symm)) a.correction

def constant : ConstantPath R u :=
  ⟨a.m,a.orbit,a.mixed,a.tangent,a.analytic⟩

end PhysicalPath

theorem PhysicalPaths.paths (h : PhysicalPaths dom D R) : Paths dom D R := by
  intro u
  obtain ⟨a⟩ := h u
  exact ⟨a.constant⟩

end Planar.Interior.Tests
