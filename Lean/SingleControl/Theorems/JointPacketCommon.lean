module
public import SingleControl.Theorems.JointPacketSource

/-! # One signed grid for every profile and every choice of slot amplitudes -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate SingleControl.Cone.Passive
open scoped Topology ContDiff

variable {Ω E Γ : Set Plane} {dom : Domain (interior Ω) Γ}
    {c : Arcs (interior Ω) Γ} {p : Densities c} {I : Law p}
    {L δ t h u τ T M N α l Q gain r R B₁ B₂ J O R₀ D A : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ χ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f Ω E δ} {v₀ : Setup f c p I.φ}
    {B : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B F U} {q : Window B U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior Ω) E δ R₀}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ} {Φ : Inlet.Fibre p t → ℝ → ℝ} {G : LevelGrid K₀ K h}
variable {ι : Type} [Fintype ι] {Ψ : ι → ℝ → ℝ}


/-- Actual spatial sources. The level cells, bump and normalization are
shared. Only the integral in the numerator of each strength varies. -/
structure JointSources (tube : Tube f Ω E δ) (v₀ : Setup f c p I.φ)
    (q : Window B U u) (e : Persistent dom B F U) (j : Inlet.Fibre p t) [Live I B j U]
    (K₀ K : Set ℝ) (prep : Calibration.Preparation b) (Ψ : ι → ℝ → ℝ) (χ : ℝ → ℝ)
    (τ T h M gain r R B₂ J O : ℝ) where
  grid : LevelGrid K₀ K h
  used : ∀ k ∈ grid.cells, ∃ v ∈ K₀, nearestLevel h v = k
  source : ∀ i, TiledSource tube dom v₀ prep B K (q.data e j).C τ T h M gain r R B₂ J
    (Fintype.card ι * O) (testTrace f v₀.θ dom B F j u (Ψ i))
  size : ∀ i k, k ∈ grid.cells →
    |gridStrength I f v₀.θ B χ (testTrace f v₀.θ dom B F j u (Ψ i)) prep gain h j k| ≤
      (R^2/r^3)/gain
  coefficient : ∀ i k, k ∈ grid.cells → Fintype.card ι * O *
    |gridStrength I f v₀.θ B χ (testTrace f v₀.θ dom B F j u (Ψ i)) prep gain h j k| ≤ 1
  formula : ∀ i, (source i).χ = gridMultiplier grid χ
    (gridStrength I f v₀.θ B χ (testTrace f v₀.θ dom B F j u (Ψ i)) prep gain h j)

variable [Live I B j U] (S : JointSources tube v₀ q e j K₀ K prep Ψ χ τ T h M gain r R B₂ J O)

def JointSources.strength (_S : JointSources tube v₀ q e j K₀ K prep Ψ χ τ T h M gain r R B₂ J O)
    (i : ι) (k : ℤ) :=
  gridStrength I f v₀.θ B χ (testTrace f v₀.θ dom B F j u (Ψ i)) prep gain h j k

def JointSources.combined (d : ι → ℝ) (s : ℝ) := ∑ i, d i * (S.source i).χ s

theorem JointSources.coefficient_bound (d : ι → ℝ) (hd : ∀ i, |d i| ≤ O)
    (k : ℤ) (hk : k ∈ S.grid.cells) :
    |∑ i, d i * S.strength i k| ≤ 1 :=
  joint_amplitude_bound (fun i => S.coefficient i k hk) hd

theorem JointSources.combined_eq (d : ι → ℝ) :
    S.combined d = gridMultiplier S.grid χ (fun k => ∑ i, d i * S.strength i k) := by
  funext s
  unfold combined
  simp only [S.formula]
  exact joint_grid_formula _ _ _ _ _

theorem JointSources.combined_bound (d : ι → ℝ) (hd : ∀ i, |d i| ≤ O) (s : ℝ) :
    |S.combined d s| ≤ 1 :=
  joint_amplitude_bound (fun i => (S.source i).bound s) hd

theorem JointSources.combined_smooth (d : ι → ℝ) : ContDiff ℝ ∞ (S.combined d) :=
  ContDiff.sum fun i _ => contDiff_const.mul (S.source i).smooth

theorem joint_sources (tube : Tube f Ω E δ)
    (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c v₀.θ)
    (hθ : 0 < v₀.θ) (hL : v₀.θ+c.L < L) (hk : K ⊆ q.levels) (hc : IsCompact K)
    (hc₀ : IsCompact K₀) (hi : K₀ ⊆ interior K) (hp : ∀ i, tsupport (Ψ i) ⊆ B.a j '' K₀)
    (hs : ∀ i, ContDiff ℝ ∞ (Ψ i)) (prep : Calibration.Preparation b) (ht : 0 < τ)
    (ha : τ < Real.pi) (hl : 0 < l) (hQ : 0 < Q)
    (hH : 1/l ≤ M) (hd : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q) (O : ℝ) :
    ∃ (χ : ℝ → ℝ) (N : ℝ), ShapeJet χ τ N ∧
    ∃ r > 0, ∃ R > 0, ∃ B₂ ≥ 0, ∃ J ≥ 0, ∃ gain ≥ 1, ∀ T ∈ Ioc (0:ℝ) 1,
      ∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty
        (JointSources tube v₀ q e j K₀ K prep Ψ χ τ T (gain*h) M gain r R B₂ J O) := by
  obtain ⟨χ,N,hw⟩ := grid_shape ht
  obtain ⟨Φ,D,hm⟩ := grid_masks q e a hc hk
  obtain ⟨A,_,hf⟩ := periodic_jet f.length (a.smooth _ (Inlet.inlet_trace p))
    (fullTrace_periodic f v₀.θ p.u)
  have hi' := hi.trans interior_subset
  have hp' i := (hp i).trans (image_mono (hi'.trans hk))
  obtain ⟨r,hr,R,hR,hc'⟩ :=
    joint_cell_bounds (K₀ := K₀) q e a hθ hL hk hc hp' hs prep ht ha hw hl hQ hd
  let B₁ := max τ (max B.high (4*(4*1*D)*(N*(A*A+A+1))))
  have hh : B.high ≤ B₁ := le_max_of_le_right (le_max_left _ _)
  have hj : 4*(4*1*D)*(N*(A*A+A+1)) ≤ B₁ := le_max_of_le_right (le_max_right _ _)
  have hτ : τ ≤ B₁ := le_max_left _ _
  have h₁ := ht.trans_le hτ
  obtain ⟨g,hg',hb'⟩ := grid_gain hr hR (Fintype.card ι * O)
  let gain := max 1 g
  have hg : 0 < gain := zero_lt_one.trans_le (le_max_left _ _)
  have hb (y : ℝ) (hy : |y| ≤ R^2/r^3/gain) :=
    hb' y (hy.trans (div_le_div_of_nonneg_left (by positivity) hg' (le_max_right _ _)))
  obtain ⟨B₂,J,data⟩ := prep_bounds tube v₀.field.smooth prep h₁.le (Fintype.card ι * O)
  refine ⟨χ,N,hw,r,hr,R,hR,B₂,data.nn,J,data.decay_nn,gain,le_max_left _ _,fun T hT => ?_⟩
  have hq := hk.trans (q.sub.trans e.inside)
  have hu : ∀ᶠ d : ℝ in 𝓝[>] 0, B₁*d < B.low :=
    (scale_down h₁).eventually (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds B.positive))
  have hδ : ∀ᶠ d : ℝ in 𝓝[>] 0, d < δ :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds tube.depth)
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, d < T^2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (pow_pos hT.1 2))
  suffices H₀ : ∀ᶠ d : ℝ in 𝓝[>] 0,
      Nonempty (JointSources tube v₀ q e j K₀ K prep Ψ χ τ T d M gain r R B₂ J O) from
    (scale_down hg).eventually H₀
  filter_upwards [level_grid hc₀ hi,hc',hu,hδ,hsmall,cell_labels (f := f)
    (θ := v₀.θ) (C₀ := (q.data e j).C) B hc hq hT.1 τ]
      with d hG hcontrol hsmall₁ hδ hsmall₂ hlabel
  classical
  obtain ⟨G₀⟩ := hG
  let G : LevelGrid K₀ K d :=
    ⟨G₀.cells.filter (fun k => ∃ v ∈ K₀, nearestLevel d v = k),G₀.pos,G₀.small,
      fun k hk => G₀.keep k (Finset.mem_filter.mp hk).1,
      fun v hv => Finset.mem_filter.mpr ⟨G₀.covers v hv,v,hv,rfl⟩⟩
  choose src hsrc using fun i =>
    grid_source tube q e a hθ hL hk hi' (hp i) (hs i) hm hw ha hr hR hg (hcontrol G i)
      hf hb h₁.le hj hh hτ hsmall₁ hl hH hd hlabel data hT hδ hsmall₂.le
  refine ⟨⟨G,fun _ h => (Finset.mem_filter.mp h).2,src,?_,?_,hsrc⟩⟩
  · exact fun i k hk => (((hcontrol G i).2 j k hk).2.2 (q.primary e j)).2.size hg
  intro i k hk
  have hy := (hb _ ((((hcontrol G i).2 j k hk).2.2 (q.primary e j)).2.size hg)).2
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans hy

end SingleControl.SignedRealization
