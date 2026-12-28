module
public import SingleControl.SignedRealizationBounds

/-! # Signed vorticity and physical arclength calibration -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}

variable {ψ φ : ℝ → ℝ}

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

/-- The level multiplier, its spatial realization across all branches,
and the prescribed height labels on each one. The common amplitude
bound O controls every permitted temporal modulation. -/
def SpatialTiles (I : Law p) (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (K : Set ℝ)
    (C₀ : Inlet.Fibre p t → Prop) (V : Plane → Plane) (p₁ : Calibration.Preparation b₁)
    (τ T h H₁ gain r₁ R₁ B₁ O : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → ℝ) (g : ι → ℝ → ℝ) (κ χ : ℝ → ℝ)
    (_ : Calibration.Tiles L h r₁ R₁ gain p₁ v g κ ψ (fullTrace f θ I.φ)),
      Calibration.Windows L h B₁ (f.flux (-V)) v g ∧
      Labels f θ B K C₀ τ T h g κ ∧ (∀ s, |κ s| ≤ H₁) ∧
      ContDiff ℝ ∞ χ ∧ (∀ t, O * |χ t| ≤ 1) ∧
      fullTrace f θ (fun s => I.φ s * χ (p.u s)) = Calibration.wall g

theorem level_trace (I : Law p) {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) :
    Inlet.Trace c (fun s => I.φ s * χ (p.u s)) :=
  ⟨I.trace.smooth.mul (hs.comp p.smooth_u),fun s hs => by rw [I.trace.off s hs,zero_mul]⟩

theorem SpatialTiles.enlarge (w : SpatialTiles I f θ B K C₀ V p₁ τ T h H₁ gain r₁ R₁ B₁ O ψ)
    (hb : B₁ ≤ B₂) : SpatialTiles I f θ B K C₀ V p₁ τ T h H₁ gain r₁ R₁ B₂ O ψ := by
  obtain ⟨ι,_,v,g,κ,χ,w₀,w₁,hw⟩ := w
  exact ⟨ι,_,v,g,κ,χ,w₀,windows_mono w₁ hb,hw⟩

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff

variable {L h u τ l Q s θ t v r M R d T O gain : ℝ} {K K₀ U : Set ℝ}
    {k n : ℤ} {b φ χ ψ : ℝ → ℝ} {f : Frame L}
    {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}
    {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)} {i j : Inlet.Fibre p t}
    {e : Persistent dom B F U} {q : Window B U u} {a : Aligned f c θ}
    {prep : Calibration.Preparation b}

variable {A D N H B₁ : ℝ} {G : LevelGrid K₀ K h}
    {Φ : Inlet.Fibre p t → ℝ → ℝ} {β : ℤ → ℝ}
    {V : Plane → Plane}

variable {C : Inlet.Fibre p t → Prop} {z w : GridSlot p t G}

def gridTiles [Live I B j U] (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hθ : 0 < θ) (hL : θ+c.L < L) (hk : K ⊆ q.levels)
    (hi : K₀ ⊆ K) (hp : tsupport ψ ⊆ B.a j '' K₀) (hs : ContDiff ℝ ∞ ψ)
    (hm : ∀ i, GridMask I f θ B K i (Φ i) D) (hw : ShapeJet χ τ N) (ht : τ < Real.pi)
    (hr : 0 < r) (hR : 0 < R) (hg : 0 < gain)
    (hc : GridControls I f θ B χ (testTrace f θ dom B F j u ψ) prep r R G (q.data e j).C) :
    Calibration.Tiles L h r R gain prep (gridHeight (p := p) (t := t) (G := G))
      (gridAmplitude f θ p χ Φ
        (gridStrength I f θ B χ (testTrace f θ dom B F j u ψ) prep gain h j))
      (gridTag f θ B (q.data e j).C G) (testTrace f θ dom B F j u ψ) (fullTrace f θ I.φ) := by
  have hq := hk.trans (q.sub.trans e.inside)
  have hp' := hp.trans (image_mono (hi.trans hk))
  have hh (z : GridSlot p t G) := (G.keep _ z.2.property).trans hq
  have hc' (z : GridSlot p t G) := hc.2 z.1 z.2 z.2.property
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
  · exact fun z x hx => ((hc' z).2.2 hx.1).1 x hx.2
  · rintro z ⟨s,hz⟩
    rw [grid_selected hz.1]
    exact ((hc' z).2.2 hz.1).2
  · exact fun z _ hz => (grid_tag (z := z) (C := (q.data e j).C) a hq hz.2).1 hz.1
  · exact fun z _ hz w hn => grid_other a hq hm hw ht hz hn
  intro z x hx
  rw [grid_selected hx.1]
  exact grid_equal q e a hp' hk hm hx χ prep gain

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff

variable {L h u τ l Q s θ t v r M R d T O gain : ℝ} {K K₀ U : Set ℝ}
    {k n : ℤ} {b φ χ ψ : ℝ → ℝ} {f : Frame L}
    {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}
    {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)} {i j : Inlet.Fibre p t}
    {e : Persistent dom B F U} {q : Window B U u} {a : Aligned f c θ}
    {prep : Calibration.Preparation b}

variable {A D N H B₁ : ℝ} {G : LevelGrid K₀ K h}
    {Φ : Inlet.Fibre p t → ℝ → ℝ} {β : ℤ → ℝ}
    {V : Plane → Plane}

variable {C : Inlet.Fibre p t → Prop} {z w : GridSlot p t G}

theorem grid_spatial [Live I B j U] (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hθ : 0 < θ) (hL : θ+c.L < L) (hk : K ⊆ q.levels)
    (hi : K₀ ⊆ K) (hp : tsupport ψ ⊆ B.a j '' K₀) (hs : ContDiff ℝ ∞ ψ)
    (hm : ∀ i, GridMask I f θ B K i (Φ i) D) (hw : ShapeJet χ τ N) (ht : τ < Real.pi)
    (hr : 0 < r) (hR : 0 < R) (hg : 0 < gain)
    (hc : GridControls I f θ B χ (testTrace f θ dom B F j u ψ) prep r R G (q.data e j).C)
    (hV : InletFlux p V) (hf : Jet (fullTrace f θ p.u) 1 A)
    (hb : ∀ y : ℝ, |y| ≤ R^2/r^3/gain → |y| ≤ 1 ∧ |O| * |y| ≤ 1)
    (hn : 0 ≤ B₁) (hj : 4*(4*1*D)*(N*(A*A+A+1)) ≤ B₁) (hh : B.high ≤ B₁)
    (hτ : τ ≤ B₁) (hu : B₁*h < B.low)
    (hl : 0 < l) (hH : 1/l ≤ H)
    (hd : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q)
    (ha : ∀ {ι : Type} {g : ι → ℝ → ℝ} {μ : ℝ → ℝ},
      CellLabels f θ B K (q.data e j).C τ h g μ →
        Labels f θ B K (q.data e j).C τ T h g μ) :
    SpatialTiles I f θ B K (q.data e j).C V prep τ T h H gain r R B₁ O
      (testTrace f θ dom B F j u ψ) := by
  let := Classical.choice (finite_branches B)
  let γ := gridStrength I f θ B χ (testTrace f θ dom B F j u ψ) prep gain h j
  have hq := hk.trans (q.sub.trans e.inside)
  have hy (k : ℤ) (hmem : k ∈ G.cells) :
      |γ k| ≤ 1 ∧ |O| * |γ k| ≤ 1 := hb _ (((hc.2 j k hmem).2.2 (q.primary e j)).2.size hg)
  let til := gridTiles q e a hθ hL hk hi hp hs hm hw ht hr hR hg hc
  refine ⟨GridSlot p t G,_,gridHeight,gridAmplitude f θ p χ Φ γ,
    periodicLabel f (gridTag f θ B (q.data e j).C G),gridMultiplier G χ γ,
    periodicTiles f til,?_,ha (grid_labels a hθ hL hq hm hw ht _ G γ),?_,
    grid_smooth G hw γ,grid_bound hw ht (fun _ h => (hy _ h).2),grid_wall hm hq hw ht G γ⟩
  · exact grid_windows a hV hm hq hw ht hf (fun _ h => (hy _ h).1) hn hj hh hτ hu
  exact periodicLabel_bound f til hl hH (fun z _ => grid_slope a hq hd z)

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff

variable {L h u τ l Q s θ t v r M R d T O gain : ℝ} {K K₀ U : Set ℝ}
    {k n : ℤ} {b φ χ ψ : ℝ → ℝ} {f : Frame L}
    {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}
    {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)} {i j : Inlet.Fibre p t}
    {e : Persistent dom B F U} {q : Window B U u} {a : Aligned f c θ}
    {prep : Calibration.Preparation b}

variable {A D N H B₁ : ℝ} {G : LevelGrid K₀ K h}
    {Φ : Inlet.Fibre p t → ℝ → ℝ} {β : ℤ → ℝ}
    {V : Plane → Plane}

variable {C : Inlet.Fibre p t → Prop} {z w : GridSlot p t G}

/-- Constants are fixed before T. The amplitudes use one smooth multiplier
of the speed on all branches, with no positivity assumption on the target. -/
theorem spatial_tiles [Live I B j U] (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hθ : 0 < θ) (hL : θ+c.L < L) (hk : K ⊆ q.levels) (hc : IsCompact K)
    (hc₀ : IsCompact K₀) (hi : K₀ ⊆ interior K) (hp : tsupport ψ ⊆ B.a j '' K₀)
    (hs : ContDiff ℝ ∞ ψ) (prep : Calibration.Preparation b) (ht : 0 < τ)
    (ha : τ < Real.pi) (hV : InletFlux p V) (hl : 0 < l) (hQ : 0 < Q)
    (hH : 1/l ≤ H) (hd : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q) (O : ℝ) :
    ∃ r > 0, ∃ R > 0, ∃ B₁ > 0, ∃ gain > 0, ∀ T > 0,
      ∀ᶠ h : ℝ in 𝓝[>] 0, SpatialTiles I f θ B K (q.data e j).C V prep τ T (gain*h)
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
  suffices H₀ : ∀ᶠ d : ℝ in 𝓝[>] 0, SpatialTiles I f θ B K (q.data e j).C V prep τ T d
      H gain r R B₁ O (testTrace f θ dom B F j u ψ) from (scale_down hg).eventually H₀
  filter_upwards [level_grid hc₀ hi,hc',hu,cell_labels (f := f) (θ := θ) (C₀ := (q.data e j).C)
    B hc hq hT τ] with d hG hcontrol hsmall hlabel
  obtain ⟨G⟩ := hG
  exact grid_spatial q e a hθ hL hk hi' hp hs hm hw ha hr hR hg (hcontrol G)
    hV hf hb h₁.le hj hh hτ hsmall hl hH hd hlabel

end

end SingleControl.SignedRealization
