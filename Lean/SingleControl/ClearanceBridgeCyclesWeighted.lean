module
public import SingleControl.ClearanceBridgeCyclesSchedule

/-! # Individual correction traces and level selectors with recorded reversals -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Playback
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

open SingleControl.SignedRealization
variable {I : Law p} {χ : Plane → ℝ} {q : ℝ → ℝ}

def Runs (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (B : Extension.Flow (closure Ω) χ) (r : ℝ) :=
  ∀ C : Set Plane, IsCompact C →
    (∀ b ∈ Icc 0 r, ∀ x ∈ C, B.Φ (-b) x ∉ inlet c) →
      ∀ l v : Cut.Passage Ω, v.active = l.active →
        EqOn v.back (B.Φ (-r) ∘ l.back) l.active → MapsTo l.back l.active C →
        Prefix dom c Y φ (l.operator dom.isOpen) (v.operator dom.isOpen)

theorem weighted_pairs (hY : ProfileLift p Y)
    (hq : Signed.Positive p I.φ q ∨ Available dom c Y I.φ q)
    (hψ : Inlet.Trace c (I.φ+q)) (hn : ∃ y, (I.φ+q) y ≠ 0) :
    ∃ g : Switched.Stream, Weighted p (I.φ+q) g ∧
      ∃ B : Extension.Flow (closure Ω) (-g.ψ),
      B.Z ∈ SingleControl.Chart.sources Ω (inlet c) ∧ ∀ S : ℝ, 0 < S → Runs dom c Y I.φ B S := by
  obtain ⟨u,_,_⟩ := Cut.clearing_cut dom hY
  obtain ⟨D,hD⟩ := c.aligned_chart dom
  have h := domain_whole_wall dom
  have lifts (pa : GatePair) : ∃ m : @HarmonicLifts pa _ _ D,
      Nonempty (@TraceLifts pa _ _ D m) := by
    obtain ⟨m⟩ := h.harmonic_lifts h.dirichlet_solver hD.oriented hD.embedded
    exact ⟨m,m.trace_lifts h hD.oriented⟩
  obtain ⟨m₀,⟨j₀⟩⟩ := lifts p.gates
  have hcone : ConeRealization dom p Y I.φ := by
    intro T η ε
    exact Cone.Passive.realization dom hY I.trace I.nonzero
  obtain ⟨m,⟨j⟩⟩ := lifts (Wall.pair p hψ hn)
  obtain ⟨g,hg,B,hB,hpair⟩ := weighted_travel hψ hn hD j dom hY u j₀ zero_lt_one
  refine ⟨g,hg,B,hB,?_⟩
  intro S hS C hC hp l r hw hb hs
  exact pair_prefix hpair dom hB (isCompact_Icc.image c.smooth.continuous).isClosed
    (inlet_on_wall dom c) (inlet_nonempty c) hC hp hS hw hb hs
    (fun _ hσ => hq.elim (fun h => Signed.positive_push hψ hn j hY I.trace hD hcone h hσ)
      (fun h => copies_push hψ hn j hY I.trace hD h hσ))
    (fun _ hσ => copies_pull j₀ hY I.trace hD hcone hσ)

end SingleControl.ClearanceBridge.Playback
