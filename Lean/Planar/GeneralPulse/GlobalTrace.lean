module

public import Planar.Travel.Arclength
public import Boundary.FirstStream
public import Boundary.SmoothCutoff

/-! # Smooth spatial lift of the incoming vorticity

The trace is prescribed on the original inlet in arclength coordinates.
It vanishes on the entire remaining wall, including the endpoints. -/

@[expose] public noncomputable section
namespace Planar.GeneralPulse
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open ArcControl Travel
open scoped ContDiff Topology

variable {Ω Γ : Set Plane}

/-- Extend an arbitrary smooth inlet datum and keep compact support on the plane. -/
theorem trace_extension_compact (dom : Domain Ω Γ) {c : Arcs Ω Γ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hoff : ∀ y ∉ Ioo 0 c.L, φ y = 0) :
    ∃ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ y ∈ region c, ψ (c.ξ y) = φ y) ∧
      ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → ψ x = 0 := by
  obtain ⟨d,hd⟩ := c.aligned_chart dom
  let g := φ ∘ c.inletPos
  have hg : ContDiff ℝ ∞ g := hφ.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hzero (y : ℝ) (hy : y ∉ Ioo (1:ℝ) 2) : g y = 0 :=
    hoff _ (mt c.inlet_iff.mp hy)
  obtain ⟨v,hv,hi,ho⟩ := d.extend_trace hg (fun y hy =>
    hzero y fun h => hy ⟨h.1.le,by linarith [h.2]⟩)
  obtain ⟨ψ,hψ,hk,_,he,_⟩ := smooth_restriction dom.bounded.isCompact_closure
    isOpen_univ (subset_univ _) hv.contDiffOn
  have htrace (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) : ψ (d.ξ y) = g y :=
    (he (d.wall (d.image hy)).1).trans (hi y hy)
  refine ⟨ψ,hψ,hk,?_,?_⟩
  · intro y hy
    rcases hy with hi|ho
    · obtain ⟨u,hu,rfl⟩ := inlet_label hi
      rw [← hd.inlet _ (Ioo_subset_Icc_self hu)]
      exact htrace u (PotentialData.inlet_sub hu)
    · obtain ⟨u,hu,rfl⟩ := outlet_label ho
      rw [← hd.outlet _ (Ioo_subset_Icc_self hu),htrace _ (PotentialData.outlet_sub hu),
        hzero _ (fun h => by linarith [h.2,hu.1])]
      exact (hoff _ (fun h => by linarith [h.2, (c.outlet_iff.mpr hu).1, c.gap])).symm
  · intro x hx hout
    by_cases him : x ∈ d.ξ '' Ioo (0:ℝ) 5
    · obtain ⟨u,hu,rfl⟩ := him
      rw [htrace u hu]
      exact hzero _ fun h => hout ⟨_,c.inlet_iff.mpr h,(hd.inlet _ (Ioo_subset_Icc_self h)).symm⟩
    · exact (he hx.1).trans (ho x hx him).self_of_nhds

theorem trace_extension (dom : Domain Ω Γ) {c : Arcs Ω Γ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hoff : ∀ y ∉ Ioo 0 c.L, φ y = 0) :
    ∃ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ y ∈ region c, ψ (c.ξ y) = φ y := by
  obtain ⟨ψ,hψ,_,he,_⟩ := trace_extension_compact dom hφ hoff
  exact ⟨ψ,hψ,he⟩

end Planar.GeneralPulse
