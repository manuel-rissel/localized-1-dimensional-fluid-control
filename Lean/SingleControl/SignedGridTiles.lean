module
public import SingleControl.SignedGridControls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Calibrated arclength tiles before taking periodic representatives -/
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


def gridTiles (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hθ : 0 < θ) (hL : θ+c.L < L) (hk : K ⊆ q.levels)
    (hi : K₀ ⊆ K) (hp : tsupport ψ ⊆ B.a j '' K₀) (hs : ContDiff ℝ ∞ ψ)
    (hm : ∀ i, GridMask f θ B K i (Φ i) D) (hw : ShapeJet χ τ N) (ht : τ < Real.pi)
    (hr : 0 < r) (hR : 0 < R) (hg : 0 < gain)
    (hc : GridControls f θ B χ (testTrace f θ dom B F j u ψ) prep r R G) :
    Calibration.Tiles L h r R gain prep (gridHeight (p := p) (t := t) (G := G))
      (gridAmplitude f θ p χ Φ
        (gridStrength f θ B χ (testTrace f θ dom B F j u ψ) prep gain h j))
      (gridTag f θ B (q.data e j).C G) (testTrace f θ dom B F j u ψ) (fullTrace f θ p.u) := by
  have hq := hk.trans (q.sub.trans e.inside)
  have hp' := hp.trans (image_mono (hi.trans hk))
  have hh (z : GridSlot p t G) := (G.keep _ z.2.property).trans hq
  have hc' (z : GridSlot p t G) := hc.2 z.1 z.2 z.2.property
  have hv (z : GridSlot p t G) :
      fullTrace f θ p.u (cellCenter θ B h z.1 z.2) = meshLevel h z.2 :=
    branch_value a (hh z (level_center G.pos _)) _
  refine ⟨gridRegion θ B (q.data e j).C,
    fun z => cellCenter θ B h z.1 z.2,fun z => cellSlope f θ B h z.1 z.2,
    fun z => cellWindow f θ p χ h z.2,hr,hR,hg,G.pos,?_,?_,?_,?_,?_,hc.1.2.2,
    (copy_smooth q e a hp' hs).continuous.measurable,
    fun _ h₁ h₂ => grid_off q e a hθ hL hk hi hp h₁ h₂,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun z _ hx => region_inside hθ hL (hh z) _ hx.2
  · intro z
    by_cases hz : (q.data e j).C z.1
    · rw [grid_selected hz]; exact (hc' z).1
    rw [grid_rejected hz]; exact MeasurableSet.empty
  · exact fun _ z w hz hw => grid_disjoint (z := z) (w := w) a hq hz.2 hw.2
  · exact fun z x hx => (hc' z).2.1 x hx.2
  · exact fun z => Ioo_subset_Icc_self (branch_mem hθ hL (hh z (level_center G.pos _)) _)
  · intro z
    exact (hw.jet.smooth.continuous.comp
      (((a.smooth _ (Inlet.inlet_trace p)).continuous.sub continuous_const).div_const h)).measurable
  · intro z x _
    unfold cellWindow tileWindow
    rw [abs_of_nonneg (hw.range _).1]
    exact (hw.range _).2.trans hc.1.1
  · intro z x hx
    rw [hv z]
    exact (cell_radius (grid_locate (z := z) a hq hx.2).1).trans
      (mul_le_mul_of_nonneg_right hc.1.2.1 G.pos.le)
  · rintro z ⟨s,hz⟩
    rw [grid_selected hz.1,hv z]
    exact (hc' z).2.2
  · exact fun z _ hz => (grid_tag (z := z) (C := (q.data e j).C) a hq hz.2).1 hz.1
  · exact fun z _ hz w hn => grid_other a hq hm hw ht hz hn
  intro z x hx
  rw [grid_selected hx.1,hv z]
  exact grid_equal q e a hp' hk hm hx χ prep gain

end SingleControl.Signed
