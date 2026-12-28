module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Interaction
public import Planar.InteriorProof.Prop

/-!
# From the linear trace problem to propagation

All terms of TraceData are constructed from the physical velocity
tests. The normal coefficients, mixed moments, Green formula and
localization do not require a density assumption. The finite-codimension
input is used only to obtain concentration and the admissible split.
-/
@[expose] public noncomputable section
namespace Planar.Interior

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ D : Set Plane} {dom : Domain Ω Γ}
    {E : Submodule ℝ (X Ω)} {R : Returns.Rule (X Ω)}

namespace Tests

def TraceRich (dom : Domain Ω Γ) (D : Set Plane) (G : WallGeometry Ω) : Prop :=
  FiniteDimensional ℝ ((Lp ℝ 2 angularMeasure) ⧸
    (LinearMap.range (τ G : tests dom D →ₗ[ℝ] _)).topologicalClosure)

variable {G : WallGeometry Ω}

theorem concentration (hr : TraceRich dom D G) :
    Concentrates (traceForm G.b (τ G : tests dom D →ₗ[ℝ] _)) (range G.b) := by
  let M := (LinearMap.range (τ G : tests dom D →ₗ[ℝ] _)).topologicalClosure
  let : FiniteDimensional ℝ ((Lp ℝ 2 angularMeasure) ⧸ M) := hr
  exact concentrates_of_local_tests _ (τ G) M.mkQ
    (by rw [Submodule.ker_mkQ])
    (wallQ_continuous G.b) (traceForm_self G.b (τ G)) (local_wall_tests G.b)

theorem prescribed (hr : TraceRich dom D G) (hG : WallFlux Ω G.γ)
    (u : tests dom D) {x : Plane} (hx : x ∈ Ω) :
    ∃ v : tests dom D, B v v ∈ tests dom D ∧ field v x = field u x := by
  let M := (LinearMap.range (τ G : tests dom D →ₗ[ℝ] _)).topologicalClosure
  let : FiniteDimensional ℝ ((Lp ℝ 2 angularMeasure) ⧸ M) := hr
  obtain ⟨v,_,hv,_,_,he,_⟩ :=
    split_preserving G.b G.mean G.spans (τ G) M.mkQ
      (by rw [Submodule.ker_mkQ]) (evaluation x (subset_closure hx)) u
  refine ⟨v,(localize _ _).mpr ?_,?_⟩
  · intro p
    have h := green G v hG p
    rw [traceForm_self,hv,map_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · rw [field_eq,field_eq]
    exact congrArg vectorEquiv.symm he

/-- The local spanning property for point values before imposing admissibility. -/
def AllValues (dom : Domain Ω Γ) (D : Set Plane) : Prop :=
  ∀ x ∈ Ω, ∀ y : Plane, ∃ u : tests dom D, field u x = y

def Paths (dom : Domain Ω Γ) (D : Set Plane) (R : Returns.Rule (X Ω)) : Prop :=
  ∀ u : tests dom D, Nonempty (ConstantPath R u)

theorem flowData (hav : tests dom D ≤ E) (hr : TraceRich dom D G)
    (hG : WallFlux Ω G.γ) (hpoint : AllValues dom D)
    (hpath : Paths dom D R) (hR : Returns.Stable R E) : FlowData E D := by
  apply FlowData.of_values
  intro x hx y
  obtain ⟨u,hu⟩ := hpoint x hx y
  obtain ⟨v,hv,he⟩ := prescribed hr hG u hx
  obtain ⟨a⟩ := hpath v
  exact ⟨a.m,⟨a.invariant hR (hav v.property) (hav hv), a.analytic⟩,
    (he.trans hu) ▸ a.tangent x hx⟩

/-- The trace package uses the physical trace and the actual bilinear
convection. Invariance of the constant returns supplies interaction. -/
theorem traceData (hsub : D ⊆ Ω) (hav : tests dom D ≤ E)
    (hr : TraceRich dom D G) (hG : WallFlux Ω G.γ)
    (hpath : Paths dom D R) (hc : IsClosed (E : Set (X Ω)))
    (hR : Returns.Stable R E) : Nonempty (TraceData E) := by
  refine ⟨⟨tests dom D, hav, G.n, B, traceForm G.b (τ G), G.coeff, range G.b,
    range_nonempty G.b, wall_detects G.b G.mean G.spans, concentration hr,
    fun p u => green G u hG p, fun u => (localize u u).mpr, ?_, G.normals⟩⟩
  intro u v hu hv hb
  obtain ⟨a⟩ := hpath u
  exact a.interaction hsub hc hR hu hb v hv

theorem classification (hD : IsOpen D) (hsub : D ⊆ Ω) (hne : D.Nonempty)
    (hl : LocalCurls E D) (hr : TraceRich dom D G) (hG : WallFlux Ω G.γ)
    (hpoint : AllValues dom D) (hpath : Paths dom D R)
    (hc : IsClosed (E : Set (X Ω))) (hR : Returns.Stable R E) :
    Propagates E ∧ Nonempty (TraceData E) := by
  have hav := (tests_le_iff dom).mpr hl
  exact ⟨propagates_of_flows dom D hD hsub hne hl (flowData hav hr hG hpoint hpath hR),
    traceData hsub hav hr hG hpath hc hR⟩

end Tests
end Planar.Interior
