module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Green
public import Planar.InteriorProof.PropMotion

/-!
# Constant returns on physical test fields

The inverse-curl lift identifies invariance under a constant return with
curl invariance. Differentiating in the strong velocity space gives (4.8).
-/

@[expose] public section
noncomputable section
namespace Planar.Interior

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ D : Set Plane} {dom : Domain Ω Γ} {E : Submodule ℝ (X Ω)}
    {R : Returns.Rule (X Ω)}

def liftEvolution (dom : Domain Ω Γ) (e : VorticityEvolution Ω D) (t : ℝ) :
    X Ω →L[ℝ] X Ω :=
  (reconstruction dom.curl_bijective).toContinuousLinearMap.comp ((e.U t).comp (curl Ω))

namespace Tests

/-- A constant-path return with generator on smooth patch tests. -/
structure ConstantPath (R : Returns.Rule (X Ω)) (u : tests dom D) where
  m : InteriorMotion Ω D
  orbit : ∀ t : ℝ, R u.val u.val (B u u) (liftEvolution dom m.ev t)
  mixed : ∀ v : tests dom D, m.ev.transport (curl Ω v.val) +
    m.ev.correction (curl Ω v.val) = scalarB u v + scalarB v u
  tangent : ∀ x ∈ Ω, m.Tangent x (field u x)
  analytic : m.ev.AnalyticResponse

variable {u : tests dom D}

theorem ConstantPath.invariant (a : ConstantPath R u)
    (hR : Returns.Stable R E) (hu : u.val ∈ E) (hb : B u u ∈ E) :
    a.m.ev.Invariant E := by
  intro t v hv
  exact ⟨_,hR _ _ _ _ (a.orbit t) hu hu hb v hv,(curl_reconstruction dom.curl_bijective _).symm⟩

theorem ConstantPath.linearized (a : ConstantPath R u) (hD : D ⊆ Ω) (v : tests dom D) :
    HasDerivAt (fun t => liftEvolution dom a.m.ev t v.val)
      (B u v + B v u) 0 := by
  have hd := a.m.ev.generator _ (patchTests_mono hD ((tests_iff dom v.val).mp v.property).1)
  rw [a.mixed] at hd
  have h := (reconstruction dom.curl_bijective).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
  have he : (reconstruction dom.curl_bijective) (scalarB u v + scalarB v u) = B u v + B v u :=
    map_add _ _ _
  rw [← he]
  exact h

/-- The steady interaction rule. Closure is needed only at the difference quotient. -/
theorem ConstantPath.interaction (a : ConstantPath R u) (hD : D ⊆ Ω)
    (hc : IsClosed (E : Set (X Ω))) (hR : Returns.Stable R E)
    (hu : u.val ∈ E) (hb : B u u ∈ E) (v : tests dom D) (hv : v.val ∈ E) :
    B u v + B v u ∈ E := by
  apply hc.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp (a.linearized hD v))
  apply Eventually.of_forall
  intro t
  rw [slope_def_module]
  exact E.smul_mem _ (E.sub_mem (hR _ _ _ _ (a.orbit t) hu hu hb _ hv)
    (hR _ _ _ _ (a.orbit 0) hu hu hb _ hv))

end Tests
end Planar.Interior
