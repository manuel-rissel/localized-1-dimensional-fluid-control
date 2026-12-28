module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.ArcProof.Traces
public import Boundary.Advance

/-!
# Paired boundary control for prescribed arcs and densities

Choose the auxiliary boundary chart before the fluid data. Its two smooth
normalized densities encode the supplied arclength profiles. Only the
connection between the two arcs can leave the control set. The two Green
identities contain no contribution from this connection.
-/
@[expose] public noncomputable section
namespace Planar.ArcControl
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial

variable {Ω Γ : Set Plane}

theorem domain_whole_wall (dom : Domain Ω Γ) : Domain Ω (frontier Ω) := by
  obtain ⟨U,_,hU⟩ := dom.arc
  have hsub : Γ ⊆ frontier Ω := by rw [hU]; exact inter_subset_right
  exact ⟨dom.isOpen, dom.bounded, dom.nonempty, dom.simplyConnected, dom.smooth,
    ⟨univ,isOpen_univ,(univ_inter _).symm⟩, dom.accessible.mono hsub⟩

private theorem full_window {T : ℝ} (hT : 0 < T) {a : ℝ → ℝ}
    (ha : Control T (T/2) a) : Control T T a :=
  ⟨ha.smooth,ha.compact,ha.support.trans (Ioo_subset_Ioo (by linarith) le_rfl)⟩

set_option maxHeartbeats 1800000 in
/-- The final time window for both prescribed boundary profiles. The chosen window
may be arbitrarily short, with its length fixed before the target. -/
theorem boundary_window (dom : Domain Ω Γ) (c : Arcs Ω Γ) (p : Densities c)
    {ν T Δ : ℝ} (hν : 0 < ν) (hΔ : 0 < Δ) (hΔT : Δ < T)
    {u₀ : H Ω} (hu : u₀ ∈ Solenoidal Ω) {F : ℝ → H Ω}
    (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    {k : ℕ} (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)) (v : X Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α β : ℝ → ℝ, Control T Δ α ∧ Control T Δ β ∧
      ∃ s : Trajectory p (Wall.q₁ c.L p.u p.v) p.u ν T F α β, s.U 0 = u₀ ∧
      ∃ y : X Ω, s.U T = val Ω y ∧ ‖y-v‖ < ε ∧ L y = L v := by
  obtain ⟨d,hd⟩ := c.aligned_chart dom
  let pair : GatePair := p.gates
  have hΩ := domain_whole_wall dom
  obtain ⟨lifts⟩ := hΩ.harmonic_lifts hΩ.dirichlet_solver hd.oriented hd.embedded
  have estimates := lifts.estimates (P := L) hΩ d.wall_pair hd.embedded hd.oriented
    hν hΔ hΔT hu hF
  have reach := target_of_estimates rfl hΩ hΩ.elliptic lifts.flow hΔ hΔT hF L estimates
  obtain ⟨y,⟨α,β,hα,hβ,s,hinit,hend⟩,he,ho⟩ := reach v ε hε
  refine ⟨α,β,hα,hβ,
    ⟨s.U,s.u,s.ω,s.Dω,s.continuous,s.energy,s.value,s.curl,
      s.curl_continuous,s.curl_energy,s.momentum,?_,?_⟩,hinit,y,hend,he,ho⟩
  · intro t ht ψ hψ hk
    exact (s.normal t ht ψ hψ hk).trans (p.normal_integral hd _ _ hψ.continuous)
  · filter_upwards [s.vorticity] with t ht
    intro i ψ hψ hk
    exact (ht i ψ hψ hk).trans (p.vorticity_integral hd _ i hψ.continuous)

/-- Control on arbitrary admissible arcs with two independent amplitudes. -/
theorem paired_arc_control : PairedArcControl := by
  intro Ω Γ dom c p ν T hν hT u₀ hu F hF k _ L v ε hε
  obtain ⟨α,β,hα,hβ,h⟩ :=
    boundary_window dom c p hν (half_pos hT) (half_lt_self hT) hu hF L v hε
  exact ⟨α,β,full_window hT hα,full_window hT hβ,h⟩

end Planar.ArcControl
