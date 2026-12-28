module
public import SingleControl.Theorems.JointPacketGrid

/-! # Passive families using the prescribed multiplier on a given mesh -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
section
open SingleControl.CollarWave SingleControl.Signed
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Cone.Passive
open Planar.WallData (read read_ae)

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {Y₀ : H Ω} {L δ ρ e t : ℝ} {b ψ φ : ℝ → ℝ}
  {A E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p}
  {dom : Domain (interior A) Γ} {a : Setup f c p ψ}

variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g : ι → ℝ → ℝ} {q : ℝ → ℝ}
    {prep : Calibration.Preparation b} {T B B₁ K O R M C d h ℓ : ℝ}
    {gain lo hi τ r : ℝ} {V : Plane → Plane}


variable {J₀ : Set ℝ} {J : Inlet.Band p r} {Z : Inlet.Fibre p r → Prop}
  {χ : ℝ → ℝ} {a₀ : Setup f c p I.φ} {tube : Tube f A E δ}
  {s : Slot} {n : ℕ} {σ : Fin n → Slot} {am : Fin n → ℝ}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {duration : ℝ}

/-- Preserve the chosen multiplier through construction of the passive family. -/
theorem source_with_multiplier (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (a₀ : Setup f c p I.φ) (data : PrepBounds f δ a₀.Y prep B₁ O B K)
    {κ : ℝ → ℝ}
    (ht : Calibration.Tiles L ℓ lo hi gain prep u g κ ψ (fullTrace f a₀.θ I.φ))
    (hw : Calibration.Windows L ℓ B₁ (f.flux (-a₀.Y)) u g)
    (hlabel : Labels f a₀.θ J J₀ Z τ T ℓ g κ) (hκ : ∀ s, |κ s| ≤ M)
    (hs : ContDiff ℝ ∞ χ) (hχ : ∀ t, O * |χ t| ≤ 1)
    (he : fullTrace f a₀.θ (fun s => I.φ s * χ (p.u s)) = Calibration.wall g)
    (hT : T ∈ Ioc (0:ℝ) 1) (hf : ℓ < δ) (hl : ℓ ≤ T^2) :
    ∃ src : TiledSource tube dom a₀ prep J J₀ Z τ T ℓ M gain lo hi B K O ψ, src.χ = χ := by
  let a := change_trace tube dom a₀ (level_trace I hs)
  have hr := mul_pos (pow_pos hT.1 6) hw.width
  obtain ⟨path⟩ := passive_family tube dom a prep.smooth prep.support hr
  have hp (e : ℝ) (d : ℝ) (hd : |d| ≤ max 1 O) :=
    frozen_packet (a := a) data (path.atTime e) tube he hw hT hf hl rfl hd
  refine ⟨⟨χ,hs,hχ,hr,path,?_,?_⟩,rfl⟩
  · have h₁ := hp 0 1 (by rw [abs_one]; exact le_max_left _ _)
    have h₀ : frozen 1 g = g := by funext i; rw [frozen,one_smul]
    rw [h₀,one_smul] at h₁
    exact ⟨ι,_,u,g,b,prep,-a₀.Y,_,κ,_,ht,h₁,(path.atTime 0).represents,hlabel,hκ⟩
  intro s hr' d hd
  refine ⟨ι,inferInstance,u,frozen d g,b,prep,K,-a₀.Y,d • (path.atTime s.stop).W,?_,?_⟩
  · rw [hr']
    exact hp s.stop d (hd.trans (le_max_right _ _))
  intro t h
  rw [hr'] at h
  exact (path.atTime s.stop).scaled_represents d h

end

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


theorem grid_source [Live I B j U] (tube : Tube f Ω E δ)
    (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c v₀.θ)
    (hθ : 0 < v₀.θ) (hL : v₀.θ+c.L < L) (hk : K ⊆ q.levels)
    (hi : K₀ ⊆ K) (hp : tsupport ψ ⊆ B.a j '' K₀) (hs : ContDiff ℝ ∞ ψ)
    (hm : ∀ i, GridMask I f v₀.θ B K i (Φ i) D) (hw : ShapeJet χ τ N) (ht : τ < Real.pi)
    (hr : 0 < r) (hR : 0 < R) (hg : 0 < gain)
    (hc : GridControls I f v₀.θ B χ (testTrace f v₀.θ dom B F j u ψ) prep r R G (q.data e j).C)
    (hf : Jet (fullTrace f v₀.θ p.u) 1 A)
    (hb : ∀ y : ℝ, |y| ≤ R^2/r^3/gain → |y| ≤ 1 ∧ |O| * |y| ≤ 1)
    (hn : 0 ≤ B₁) (hj : 4*(4*1*D)*(N*(A*A+A+1)) ≤ B₁) (hh : B.high ≤ B₁)
    (hτ : τ ≤ B₁) (hu : B₁*h < B.low)
    (hl : 0 < l) (hH : 1/l ≤ M)
    (hd : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q)
    (ha : ∀ {ι : Type} {g : ι → ℝ → ℝ} {μ : ℝ → ℝ},
      CellLabels f v₀.θ B K (q.data e j).C τ h g μ →
        Labels f v₀.θ B K (q.data e j).C τ T h g μ)
    (data : PrepBounds f δ v₀.Y prep B₁ O B₂ J)
    (hT : T ∈ Ioc (0:ℝ) 1) (hδ : h < δ) (hsmall : h ≤ T^2) :
    ∃ src : TiledSource tube dom v₀ prep B K (q.data e j).C τ T h M gain r R B₂ J O
        (testTrace f v₀.θ dom B F j u ψ),
      src.χ = gridMultiplier G χ
        (gridStrength I f v₀.θ B χ (testTrace f v₀.θ dom B F j u ψ) prep gain h j) := by
  let := Classical.choice (finite_branches B)
  let γ := gridStrength I f v₀.θ B χ (testTrace f v₀.θ dom B F j u ψ) prep gain h j
  have hq := hk.trans (q.sub.trans e.inside)
  have hy (k : ℤ) (hmem : k ∈ G.cells) :
      |γ k| ≤ 1 ∧ |O| * |γ k| ≤ 1 := hb _ (((hc.2 j k hmem).2.2 (q.primary e j)).2.size hg)
  let til := gridTiles q e a hθ hL hk hi hp hs hm hw ht hr hR hg hc
  exact source_with_multiplier tube dom v₀ data (periodicTiles f til)
    (grid_windows a v₀.flux hm hq hw ht hf (fun _ h => (hy _ h).1) hn hj hh hτ hu)
    (ha (grid_labels a hθ hL hq hm hw ht _ G γ))
    (periodicLabel_bound f til hl hH (fun z _ => grid_slope a hq hd z))
    (grid_smooth G hw γ) (grid_bound hw ht (fun _ h => (hy _ h).2))
    (grid_wall hm hq hw ht G γ) hT hδ hsmall

end SingleControl.SignedRealization
