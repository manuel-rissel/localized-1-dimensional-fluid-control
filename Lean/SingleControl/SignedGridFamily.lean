module
public import SingleControl.SignedGridSpatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Spatial calibration for every sufficiently fine mesh -/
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


/-- Constants are fixed before T. The amplitudes use one smooth multiplier
of the speed on all branches, with no positivity assumption on the target. -/
theorem spatial_tiles (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hθ : 0 < θ) (hL : θ+c.L < L) (hk : K ⊆ q.levels) (hc : IsCompact K)
    (hc₀ : IsCompact K₀) (hi : K₀ ⊆ interior K) (hp : tsupport ψ ⊆ B.a j '' K₀)
    (hs : ContDiff ℝ ∞ ψ) (prep : Calibration.Preparation b) (ht : 0 < τ)
    (ha : τ < Real.pi) (hV : InletFlux p V) (hl : 0 < l) (hQ : 0 < Q)
    (hH : 1/l ≤ H) (hd : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q) (O : ℝ) :
    ∃ r > 0, ∃ R > 0, ∃ B₁ > 0, ∃ gain > 0, ∀ T > 0,
      ∀ᶠ h : ℝ in 𝓝[>] 0, SpatialTiles f θ B K (q.data e j).C V prep τ T (gain*h)
        H gain r R B₁ O (testTrace f θ dom B F j u ψ) := by
  obtain ⟨χ,N,hw⟩ := grid_shape ht
  obtain ⟨Φ,D,hm⟩ := grid_masks q e a hc hk
  obtain ⟨A,_,hf⟩ := periodic_jet f.length (a.smooth _ (Inlet.inlet_trace p))
    (fullTrace_periodic f θ p.u)
  have hi' := hi.trans interior_subset
  have hp' := hp.trans (image_mono (hi'.trans hk))
  obtain ⟨r,hr,R,hR,hc'⟩ := cell_bounds (K₀ := K₀) q e a hθ hL hk hc hp' hs prep ht ha hw hl hQ hd
  let B₁ := max τ (max B.high (4*(4*1*D)*(N*(A*A+A+1))))
  have hh : B.high ≤ B₁ := le_max_of_le_right (le_max_left _ _)
  have hj : 4*(4*1*D)*(N*(A*A+A+1)) ≤ B₁ := le_max_of_le_right (le_max_right _ _)
  have hτ : τ ≤ B₁ := le_max_left _ _
  have h₁ := ht.trans_le hτ
  obtain ⟨gain,hg,hb⟩ := grid_gain hr hR O
  refine ⟨r,hr,R,hR,B₁,h₁,gain,hg,fun T hT => ?_⟩
  have hq := hk.trans (q.sub.trans e.inside)
  have hu : ∀ᶠ d : ℝ in 𝓝[>] 0, B₁*d < B.low :=
    (scale_down h₁).eventually (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds B.positive))
  suffices H₀ : ∀ᶠ d : ℝ in 𝓝[>] 0, SpatialTiles f θ B K (q.data e j).C V prep τ T d
      H gain r R B₁ O (testTrace f θ dom B F j u ψ) from (scale_down hg).eventually H₀
  filter_upwards [level_grid hc₀ hi,hc',hu,cell_labels (f := f) (θ := θ) (C₀ := (q.data e j).C)
    B hc hq hT τ] with d hG hcontrol hsmall hlabel
  obtain ⟨G⟩ := hG
  exact grid_spatial q e a hθ hL hk hi' hp hs hm hw ha hr hR hg (hcontrol G)
    hV hf hb h₁.le hj hh hτ hsmall hl hH hd hlabel

end SingleControl.Signed
