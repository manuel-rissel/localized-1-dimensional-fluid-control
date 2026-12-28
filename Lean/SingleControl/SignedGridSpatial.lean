module
public import SingleControl.SignedGridLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # From compact speed bands to actual signed calibration data -/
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


theorem grid_spatial (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hθ : 0 < θ) (hL : θ+c.L < L) (hk : K ⊆ q.levels)
    (hi : K₀ ⊆ K) (hp : tsupport ψ ⊆ B.a j '' K₀) (hs : ContDiff ℝ ∞ ψ)
    (hm : ∀ i, GridMask f θ B K i (Φ i) D) (hw : ShapeJet χ τ N) (ht : τ < Real.pi)
    (hr : 0 < r) (hR : 0 < R) (hg : 0 < gain)
    (hc : GridControls f θ B χ (testTrace f θ dom B F j u ψ) prep r R G)
    (hV : InletFlux p V) (hf : Jet (fullTrace f θ p.u) 1 A)
    (hb : ∀ y : ℝ, |y| ≤ R^2/r^3/gain → |y| ≤ 1 ∧ |O| * |y| ≤ 1)
    (hn : 0 ≤ B₁) (hj : 4*(4*1*D)*(N*(A*A+A+1)) ≤ B₁) (hh : B.high ≤ B₁)
    (hτ : τ ≤ B₁) (hu : B₁*h < B.low)
    (hl : 0 < l) (hH : 1/l ≤ H)
    (hd : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q)
    (ha : ∀ {ι : Type} {g : ι → ℝ → ℝ} {μ : ℝ → ℝ},
      CellLabels f θ B K (q.data e j).C τ h g μ →
        Labels f θ B K (q.data e j).C τ T h g μ) :
    SpatialTiles f θ B K (q.data e j).C V prep τ T h H gain r R B₁ O
      (testTrace f θ dom B F j u ψ) := by
  let := Classical.choice (finite_branches B)
  let γ := gridStrength f θ B χ (testTrace f θ dom B F j u ψ) prep gain h j
  have hq := hk.trans (q.sub.trans e.inside)
  have hy (k : ℤ) (hmem : k ∈ G.cells) :
      |γ k| ≤ 1 ∧ |O| * |γ k| ≤ 1 := hb _ ((hc.2 j k hmem).2.2.size hg)
  let til := gridTiles q e a hθ hL hk hi hp hs hm hw ht hr hR hg hc
  refine ⟨GridSlot p t G,_,gridHeight,gridAmplitude f θ p χ Φ γ,
    periodicLabel f (gridTag f θ B (q.data e j).C G),gridMultiplier G χ γ,
    periodicTiles f til,?_,ha (grid_labels a hθ hL hq hm hw ht _ G γ),?_,
    grid_smooth G hw γ,grid_bound hw ht (fun _ h => (hy _ h).2),grid_wall hm hq hw ht G γ⟩
  · exact grid_windows a hV hm hq hw ht hf (fun _ h => (hy _ h).1) hn hj hh hτ hu
  exact periodicLabel_bound f til hl hH (fun z _ => grid_slope a hq hd z)

end SingleControl.Signed
