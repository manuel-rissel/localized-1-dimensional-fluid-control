module

public import Planar.InteriorProof.TransportSupport
public import Planar.InteriorProof.Invariants

/-!
# Compact support of the autonomous returns

Outside the union of transported supports of the initial vorticity
and the background vorticity, the solution vanishes almost everywhere.
Consequently interior smoothness suffices for membership in TestSpace.
-/
@[expose] public noncomputable section
namespace Planar.Interior.Transport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ D : Set Plane} {dom : Domain Ω Γ}

theorem linearized_compact (u : tests dom D) (t : ℝ) {v : X Ω} (hv : curl Ω v ∈ TestSpace Ω) :
    ∃ B : Set Plane, IsCompact B ∧ B ⊆ Ω ∧
      ∀ᵐ x ∂volume.restrict Ω, x ∉ B → curl Ω (linearized u t v) x = 0 := by
  obtain ⟨C,hC,hd⟩ := corrected u
  have hh (f : Scalar Ω) : ∀ᵐ x ∂volume.restrict Ω, x ∉ tsupport (Tests.ζ u) → C f x = 0 := by
    filter_upwards [hC f,ae_restrict_mem dom.isOpen.measurableSet] with x h hx hx'
    have he : planarLap (Tests.stream u) =ᶠ[𝓝 x] Tests.ζ u := by
      filter_upwards [dom.isOpen.mem_nhds hx] with y hy using Tests.laplacian u y hy
    rw [h,he.fderiv_eq,fderiv_of_notMem_tsupport ℝ hx']
    rfl
  rw [linearized_curl]
  exact compact_curl (solution u).pull C (Tests.represents u).2.1
    (Tests.represents u).2.2.1 hh (solution u).m.ev.U (solution u).m.ev.zero hd hv t

def SmoothInside (f : Scalar Ω) : Prop :=
  ∃ q : Plane → ℝ, ContDiffOn ℝ ∞ q Ω ∧ ⇑f =ᵐ[volume.restrict Ω] q

theorem linearized_test (u : tests dom D) (t : ℝ) {v : X Ω} (hv : curl Ω v ∈ TestSpace Ω)
    (hs : SmoothInside (curl Ω (linearized u t v))) :
    curl Ω (linearized u t v) ∈ TestSpace Ω := by
  obtain ⟨B,hB,hsub,h⟩ := linearized_compact u t hv
  obtain ⟨q,hq,he⟩ := hs
  obtain ⟨f,hf,hc,hs,hb,hz⟩ := smooth_restriction hB dom.isOpen hsub hq
  refine ⟨f,hf,hc,hs,?_⟩
  filter_upwards [h,he] with x hx hxe
  by_cases hxb : x ∈ B
  · exact (hb hxb).trans hxe.symm
  · exact (hz x (hxe.symm.trans (hx hxb))).trans (hx hxb).symm

end Planar.Interior.Transport
