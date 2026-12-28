module
public import SingleControl.SignedRealizationMask

/-! # One multiplier for all tied branches, including reversed orientations -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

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

theorem grid_off [Live I B j U] (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hθ : 0 < θ) (hL : θ+c.L < L) (hk : K ⊆ q.levels)
    (hi : K₀ ⊆ K) (hp : tsupport ψ ⊆ B.a j '' K₀)
    (hs : s ∈ Ico 0 L) (ho : ∀ z : GridSlot p t G, s ∉ gridRegion θ B (q.data e j).C z) :
    testTrace f θ dom B F j u ψ s = 0 ∧ gridTag f θ B (q.data e j).C G s = 0 := by
  refine ⟨?_,dite_eq_right (not_exists.mpr ho)⟩
  by_contra hn
  have hK := hi.trans hk
  have hv := copy_support q e f θ hK hp hn
  obtain ⟨i,he,_⟩ := centered_cover f hθ hL hs (e.inside (q.sub (hK hv))) rfl
  have ht := (copy_values q e a (hp.trans (image_mono hK)) i (hK hv)).2
  have hz : (q.data e j).C i := by
    by_contra h'
    rw [he] at ht
    exact hn (ht h')
  exact ho (i,⟨_,G.covers _ hv⟩) ⟨hz,_,(cell_iff G.pos).mpr rfl,he⟩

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

def gridStrength (I : Law p) (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (χ ψ : ℝ → ℝ)
    (prep : Calibration.Preparation b) (gain h : ℝ) (j : Inlet.Fibre p t) (k : ℤ) :=
  Calibration.strength gain (cellSlope f θ B h j k) (prep.M₀ (meshLevel h k))
    (fullTrace f θ I.φ (cellCenter θ B h j k)) (∫ x in cellRegion θ B h j k, cellWindow f θ p χ h k x)
    (∫ x in cellRegion θ B h j k, ψ x)

def GridControls (I : Law p) (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (χ ψ : ℝ → ℝ)
    (prep : Calibration.Preparation b) (r R : ℝ) (G : LevelGrid K₀ K h)
    (C : Inlet.Fibre p t → Prop) :=
  (1 ≤ R ∧ Real.pi ≤ R ∧ ∀ s ∈ Ico (0:ℝ) L, |ψ s| ≤ R) ∧
  ∀ i k, k ∈ G.cells →
    MeasurableSet (cellRegion θ B h i k) ∧
    (∀ s ∈ cellRegion θ B h i k, |s-cellCenter θ B h i k| ≤ R*h) ∧
    (C i → (∀ s ∈ cellRegion θ B h i k,
      |fullTrace f θ I.φ s - fullTrace f θ I.φ (cellCenter θ B h i k)| ≤ R*h) ∧
    Calibration.Bounds h r R (cellSlope f θ B h i k) (prep.M₀ (meshLevel h k))
      (fullTrace f θ I.φ (cellCenter θ B h i k)) (∫ s in cellRegion θ B h i k, cellWindow f θ p χ h k s)
      (∫ s in cellRegion θ B h i k, ψ s))

theorem grid_copy [Live I B j U] (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hp : tsupport ψ ⊆ B.a j '' q.levels) (hk : K ⊆ q.levels)
    (G : LevelGrid K₀ K h) (hi : (q.data e j).C i) (hcell : k ∈ G.cells)
    (χ : ℝ → ℝ) (prep : Calibration.Preparation b) (gain : ℝ) :
    gridStrength I f θ B χ (testTrace f θ dom B F j u ψ) prep gain h i k =
      gridStrength I f θ B χ (testTrace f θ dom B F j u ψ) prep gain h j k := by
  obtain ⟨hw,ht⟩ := cell_copy q e a hp hk G hi hcell χ
  have hv := hk (G.keep _ hcell (level_center G.pos k))
  unfold gridStrength cellSlope cellCenter
  obtain ⟨d,hd⟩ := (stable_window e q j).rigid ((class_eq e q).mp hi)
  rw [hw,ht,copy_slope q e a hi hv,copy_profile q e a hi hv]
  rcases hd.orientation with hσ|hσ
  · rw [hσ,one_mul,one_mul]
  · rw [hσ,neg_one_mul,neg_one_mul,Calibration.strength_copy]

theorem grid_equal [Live I B j U] (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hp : tsupport ψ ⊆ B.a j '' q.levels) (hk : K ⊆ q.levels)
    (hm : ∀ i, GridMask I f θ B K i (Φ i) D)
    (hs : s ∈ gridRegion θ B (q.data e j).C z)
    (χ : ℝ → ℝ) (prep : Calibration.Preparation b) (gain : ℝ) :
    gridAmplitude f θ p χ Φ
        (gridStrength I f θ B χ (testTrace f θ dom B F j u ψ) prep gain h j) z s =
      gridStrength I f θ B χ (testTrace f θ dom B F j u ψ) prep gain h z.1 z.2 *
        fullTrace f θ I.φ s * cellWindow f θ p χ h z.2 s := by
  obtain ⟨hv,he⟩ := grid_locate (z := z) a (hk.trans (q.sub.trans e.inside)) hs.2
  rw [gridAmplitude,(hm z.1).ident _ (G.keep _ z.2.property hv) he,
    grid_copy q e a hp hk G hs.1 z.2.property χ prep gain]
  rfl

theorem grid_other (a : Aligned f c θ) (hk : K ⊆ Ioo B.low B.high)
    (hm : ∀ i, GridMask I f θ B K i (Φ i) D)
    (hw : ShapeJet χ τ N) (ht : τ < Real.pi)
    (hz : s ∈ gridRegion θ B C z) (hn : w ≠ z) :
    gridAmplitude f θ p χ Φ β w s = 0 := by
  by_contra hne
  have he := grid_support hm hw ht (a.smooth _ (Inlet.inlet_trace p)).continuous
    (subset_tsupport _ hne)
  have hz' := grid_locate (z := z) a hk hz.2
  exact hn (slot_unique hk he.2.1 he.2.2 hz'.1 hz'.2)

end

end SingleControl.SignedRealization
