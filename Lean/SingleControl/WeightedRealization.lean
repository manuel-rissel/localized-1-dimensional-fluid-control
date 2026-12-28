module
public import SingleControl.CopiesPush
public import SingleControl.CopiesPull
public import SingleControl.WeightedControl
public import SingleControl.ConeHeatRealization

/-! # Weighted harmonic transport with a single physical amplitude -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

variable {D : Chart Ω (frontier Ω)} {f : C(K,Drive Ω d)}

theorem weighted_control (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0) :
    WeightedControl dom p Y φ := by
  obtain ⟨u,_,_⟩ := Cut.clearing_cut dom hY
  obtain ⟨D,hD⟩ := c.aligned_chart dom
  have h := domain_whole_wall dom
  have lifts (pa : GatePair) : ∃ m : @HarmonicLifts pa _ _ D,
      Nonempty (@TraceLifts pa _ _ D m) := by
    obtain ⟨m⟩ := h.harmonic_lifts h.dirichlet_solver hD.oriented hD.embedded
    exact ⟨m,m.trace_lifts h hD.oriented⟩
  obtain ⟨m₀,⟨j₀⟩⟩ := lifts p.gates
  have hcone : ConeRealization dom p Y φ := by
    intro T η ε
    exact Cone.Passive.realization dom hY hφ hne
  intro q hq hψ hn
  obtain ⟨m,⟨j⟩⟩ := lifts (Wall.pair p hψ hn)
  obtain ⟨g,hg,B,hB,hpair⟩ := weighted_travel hψ hn hD j dom hY u j₀ zero_lt_one
  refine ⟨g,hg,B,hB,?_⟩
  intro S hS C hC hp l r hw hb hs
  exact hpair.before dom hB (isCompact_Icc.image c.smooth.continuous).isClosed
    (inlet_on_wall dom c) (inlet_nonempty c) hC hp hS hw hb hs
    (fun _ hσ => copies_push hψ hn j hY hφ hD hq hσ)
    (fun _ hσ => copies_pull j₀ hY hφ hD hcone hσ)

end SingleControl.Reversal
