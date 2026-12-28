module
public import SingleControl.JointWallWord
public import SingleControl.WeightedTravel

/-! # The single-control property for weighted harmonic motions -/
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

def WeightedControl (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (φ : ℝ → ℝ) : Prop :=
  ∀ q : ℝ → ℝ, JointWall.Available dom c Y φ q →
    SingleControl.Inlet.Trace c (φ+q) → (∃ y, (φ+q) y ≠ 0) →
    ∃ g : Switched.Stream, Weighted p (φ+q) g ∧
      ∃ B : Extension.Flow (closure Ω) (-g.ψ),
      B.Z ∈ SingleControl.Chart.sources Ω (inlet c) ∧
      ∀ (S : ℝ), 0 < S → ∀ C : Set Plane, IsCompact C →
        (∀ t ∈ Icc (0:ℝ) S, ∀ x ∈ C, B.Φ (-t) x ∉ inlet c) →
        ∀ l r : Cut.Passage Ω, r.active = l.active →
          EqOn r.back (B.Φ (-S) ∘ l.back) l.active → MapsTo l.back l.active C →
          Before dom c Y φ (l.operator dom.isOpen) (r.operator dom.isOpen)

end SingleControl.Reversal
