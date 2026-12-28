module
public import SingleControl.ClearanceBridgeVaryPlay
public import SingleControl.ClearanceBridgeVaryLink

/-! # Variable positive travel times for any individual weighted harmonic field -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

open SingleControl.SignedRealization
variable {I : Law p} {χ : Plane → ℝ} {q : ℝ → ℝ}

def Runs (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (B : Extension.Flow (closure Ω) χ) :=
  ∀ {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A],
    ∀ S : A → ℝ, Continuous S → (∀ i, 0 < S i) →
      ∀ D : Set (A × Plane), IsCompact D →
        (∀ i, ∀ t ∈ Icc 0 (S i), ∀ x, (i,x) ∈ D → B.Φ (-t) x ∉ inlet c) →
          ∀ l v : A → Cut.Passage Ω, (∀ i, (v i).active = (l i).active) →
            (∀ i, EqOn (v i).back (B.Φ (-S i) ∘ (l i).back) (l i).active) →
            (∀ i, ∀ x ∈ (l i).active, (i,(l i).back x) ∈ D) →
            Link dom c Y φ l v

theorem weighted_pairs (hY : ProfileLift p Y)
    (hq : Signed.Positive p I.φ q ∨ JointWall.Available dom c Y I.φ q)
    (hψ : Inlet.Trace c (I.φ+q)) (hn : ∃ y, (I.φ+q) y ≠ 0) :
    ∃ g : Switched.Stream, Weighted p (I.φ+q) g ∧
      ∃ B : Extension.Flow (closure Ω) (-g.ψ),
      B.Z ∈ SingleControl.Chart.sources Ω (inlet c) ∧ Runs dom c Y I.φ B := by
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
  obtain ⟨g,hg,B,hB,hpair⟩ := uniform_weighted hψ hn hD j dom hY u j₀ zero_lt_one
  refine ⟨g,hg,B,hB,?_⟩
  intro A _ _ _ S hs' hS C hC hp l r hw hb hs
  exact hpair.link dom hB (isCompact_Icc.image c.smooth.continuous).isClosed
    (inlet_on_wall dom c) (inlet_nonempty c) C hC hs' hS hp hw hb hs
    (fun _ hW _ hσ hp => copy_push hψ hn j hY I.trace hD hq hcone hW hσ hp)
    (fun _ hW _ hσ hp => copy_pull j₀ hY I.trace hD hcone hW hσ hp)

end SingleControl.ClearanceBridge.Vary
