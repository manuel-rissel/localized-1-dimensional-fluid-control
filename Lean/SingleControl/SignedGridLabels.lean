module
public import SingleControl.SignedGridTiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Periodic labels for the active windows on every branch -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff
set_option maxHeartbeats 950000

variable {L h u τ l Q s θ t v r M R d T O gain : ℝ} {K K₀ U I : Set ℝ}
    {k n : ℤ} {b φ χ ψ : ℝ → ℝ} {f : Frame L}
    {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}
    {dom : Domain Ω Γ} {F : Finset (Probe I)} {i j : Inlet.Fibre p t}
    {e : Persistent dom B F U} {q : Window B U u} {a : Aligned f c θ}
    {prep : Calibration.Preparation b}

variable {A D N H B₁ : ℝ} {G : LevelGrid K₀ K h}
    {Φ : Inlet.Fibre p t → ℝ → ℝ} {β : ℤ → ℝ}
    {V : Plane → Plane}

variable {C : Inlet.Fibre p t → Prop} {z w : GridSlot p t G}


theorem grid_labels (a : Aligned f c θ) (hθ : 0 < θ) (hL : θ+c.L < L)
    (hk : K ⊆ Ioo B.low B.high) (hm : ∀ i, GridMask f θ B K i (Φ i) D)
    (hw : ShapeJet χ τ N) (ht : τ < Real.pi) (C : Inlet.Fibre p t → Prop)
    (G : LevelGrid K₀ K h) (β : ℤ → ℝ) :
    CellLabels f θ B K C τ h (gridAmplitude (G := G) f θ p χ Φ β)
      (periodicLabel f (gridTag f θ B C G)) := by
  refine periodic_cells a hk (grid_periodic hm) ?_
  intro s hs z hz
  obtain ⟨hd,hv,he⟩ := grid_support hm hw ht (a.smooth _ (Inlet.inlet_trace p)).continuous
    (subset_tsupport _ hz)
  have hq := G.keep _ z.2.property hv
  have hx : Aligned.branch θ B z.1 (fullTrace f θ p.u s) = s := by
    rw [Aligned.branch,← he]
    exact centered_label f hθ hL hs (he.symm ▸ Aligned.interior B z.1 (hk hq))
  exact ⟨z.1,_,hq,z.2,G.keep _ z.2.property (level_center G.pos _),hd,hx,
    grid_tag (z := z) (C := C) a hk ⟨_,hv,hx⟩⟩

theorem grid_slope (a : Aligned f c θ) (hk : K ⊆ Ioo B.low B.high)
    (hb : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q) (z : GridSlot p t G) :
    l ≤ cellSlope f θ B h z.1 z.2 := by
  have hv := G.keep _ z.2.property (level_center G.pos _)
  rw [cellSlope,cellCenter,branch_slope a (hk hv)]
  exact (hb _ _ hv).1

end SingleControl.Signed
