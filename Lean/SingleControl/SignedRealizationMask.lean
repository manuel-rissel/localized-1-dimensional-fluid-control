module
public import SingleControl.SignedRealizationChange

/-! # Independent vorticity masks over a shared speed grid -/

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

structure GridMask (I : Law p) (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (K : Set ℝ)
    (i : Inlet.Fibre p t) (φ : ℝ → ℝ) (M : ℝ) : Prop where
  jet : Jet φ 1 M
  periodic : Function.Periodic φ L
  ident : ∀ s, fullTrace f θ p.u s ∈ K →
    label f θ s = B.a i (fullTrace f θ p.u s) → φ s = fullTrace f θ I.φ s
  support : ∀ s, fullTrace f θ p.u s ∈ K →
    s ∈ tsupport φ → label f θ s = B.a i (fullTrace f θ p.u s)

theorem grid_mask (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hc : IsCompact K) (hk : K ⊆ q.levels) (i : Inlet.Fibre p t) :
    ∃ φ M, GridMask I f θ B K i φ M := by
  obtain ⟨W,ho,hw,hw',hc'⟩ := exists_open_between_and_isCompact_closure hc
    (show IsOpen q.levels from isOpen_Ioo) hk
  have hq := q.sub.trans e.inside
  have him := hc'.image_of_continuousOn ((B.smooth i).continuousOn.mono (hw'.trans hq))
  obtain ⟨g,hs,_,hg,hu⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (branch_open B hq i) him.isClosed (image_mono hw')
  have htr : Inlet.Trace c g := by
    refine ⟨hs,fun x hx => ?_⟩
    by_contra hn
    obtain ⟨v,hv,rfl⟩ := hg.subset (show x ∈ Function.support g from hn)
    exact hx (Aligned.interior B i (hq hv))
  let φ := fun x => fullTrace f θ g x * fullTrace f θ I.φ x
  have hp : Function.Periodic φ L := (fullTrace_periodic f θ g).mul (fullTrace_periodic f θ I.φ)
  have hsp := a.smooth _ (Inlet.inlet_trace p)
  have hd := (a.smooth _ htr).mul (a.smooth _ I.trace)
  obtain ⟨M,_,hm⟩ := periodic_jet f.length hd hp
  have hid (s : ℝ) (hv : fullTrace f θ p.u s ∈ W)
      (he : label f θ s = B.a i (fullTrace f θ p.u s)) : φ s = fullTrace f θ I.φ s := by
    have he' := (hu (label f θ s)).mp ⟨_,subset_closure hv,he.symm⟩
    change g (label f θ s) * _ = _
    rw [he',one_mul]
  have hsupp (s : ℝ) (hn : φ s ≠ 0) : label f θ s = B.a i (fullTrace f θ p.u s) := by
    obtain ⟨v,hv,he⟩ := hg.subset
      (show label f θ s ∈ Function.support g from left_ne_zero_of_mul hn)
    change label f θ s = B.a i (p.u (label f θ s))
    rw [← he,B.right _ (hq hv)]
  refine ⟨φ,M,hm,hp,fun s hv => hid s (hw hv),?_⟩
  intro s hv hts
  have hl : fullTrace f θ g s = 1 := by
    by_contra hn
    have hn' := (isOpen_ne_fun (a.smooth _ htr).continuous
      (continuous_const (y := (1:ℝ)))).mem_nhds hn
    have hw'' := (hsp.continuous.continuousAt (x := s)) (ho.mem_nhds (hw hv))
    obtain ⟨y,hy,hy₁,hy₂⟩ := ((mem_closure_iff_frequently.mp hts).and_eventually
      (show ∀ᶠ y in 𝓝 s, fullTrace f θ g y ≠ 1 ∧ fullTrace f θ p.u y ∈ W from
        inter_mem hn' hw'')).exists
    exact hy₁ ((hu (label f θ y)).mp ⟨_,subset_closure hy₂,(hsupp y hy).symm⟩)
  obtain ⟨v,hv,he⟩ := hg.subset
    (show label f θ s ∈ Function.support g from show fullTrace f θ g s ≠ 0 by rw [hl]; exact one_ne_zero)
  change label f θ s = B.a i (p.u (label f θ s))
  rw [← he,B.right _ (hq hv)]

theorem grid_masks (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (hc : IsCompact K) (hk : K ⊆ q.levels) :
    ∃ (Φ : Inlet.Fibre p t → ℝ → ℝ) (M : ℝ), ∀ i, GridMask I f θ B K i (Φ i) M := by
  let := Classical.choice (finite_branches B)
  choose Φ N hn using grid_mask q e a hc hk
  refine ⟨Φ,∑ i, N i,fun i => ?_⟩
  refine { hn i with jet := (hn i).jet.shrink zero_lt_one le_rfl ?_ }
  exact (Finset.single_le_sum (fun j _ => (hn j).jet.nn) (Finset.mem_univ i))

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

theorem grid_support (hm : ∀ i, GridMask I f θ B K i (Φ i) D)
    (hw : ShapeJet χ τ N) (ht : τ < Real.pi) (hc : Continuous (fullTrace f θ p.u))
    {z : GridSlot p t G} (hs : s ∈ tsupport (gridAmplitude f θ p χ Φ β z)) :
    |fullTrace f θ p.u s-gridHeight z| ≤ τ*h ∧
    fullTrace f θ p.u s ∈ meshCell h z.2 ∧
    label f θ s = B.a z.1 (fullTrace f θ p.u s) := by
  have he := grid_close hw G.pos hc (u := gridHeight z) (s := s)
    (tsupport_mul_subset_right hs)
  have hi := near_cell G.pos ht (k := z.2) he
  exact ⟨he,hi,(hm z.1).support _ (G.keep _ z.2.property hi)
    (tsupport_mul_subset_right (tsupport_mul_subset_left hs))⟩

theorem grid_jet (hm : ∀ i, GridMask I f θ B K i (Φ i) D)
    (hw : ShapeJet χ τ N) (hf : Jet (fullTrace f θ p.u) 1 A)
    (hb : ∀ k ∈ G.cells, |β k| ≤ 1) (z : GridSlot p t G) :
    Jet (gridAmplitude f θ p χ Φ β z) h (4*(4*1*D)*(N*(A*A+A+1))) := by
  have hj : Jet (fun _ => β z.2) h 1 := by
    refine ⟨contDiff_const,fun _ => hb _ z.2.property,?_,?_⟩
    · intro x; simp [G.pos.le]
    intro x; simp [sq_nonneg]
  exact (hj.mul ((hm z.1).jet.shrink G.pos G.small le_rfl) G.pos).mul
    (hf.window hw.jet G.pos G.small _) G.pos

theorem grid_periodic (hm : ∀ i, GridMask I f θ B K i (Φ i) D)
    (z : GridSlot p t G) : Function.Periodic (gridAmplitude f θ p χ Φ β z) L := by
  intro x
  rw [gridAmplitude,gridAmplitude,(hm z.1).periodic x,fullTrace_periodic f θ p.u x]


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

theorem grid_windows (a : Aligned f c θ) (hV : InletFlux p V)
    (hm : ∀ i, GridMask I f θ B K i (Φ i) D) (hk : K ⊆ Ioo B.low B.high)
    (hw : ShapeJet χ τ N) (ht : τ < Real.pi) (hf : Jet (fullTrace f θ p.u) 1 A)
    (hb : ∀ k ∈ G.cells, |β k| ≤ 1)
    (hn : 0 ≤ B₁) (hj : 4*(4*1*D)*(N*(A*A+A+1)) ≤ B₁) (hl : B.high ≤ B₁) (hτ : τ ≤ B₁)
    (hu : B₁*h < B.low) :
    Calibration.Windows L h B₁ (f.flux (-V)) (gridHeight (p := p) (t := t) (G := G))
      (gridAmplitude f θ p χ Φ β) := by
  have hz (z : GridSlot p t G) : gridHeight z ∈ Ioo B.low B.high :=
    hk (G.keep _ z.2.property (level_center G.pos _))
  have hjet := grid_jet hm hw hf hb
  have hc := hf.smooth.continuous
  refine a.windows hV ⟨f.length,G.pos,hn,fun z => (hjet z).smooth,
    grid_periodic hm,?_,?_,?_,fun z x => ((hjet z).bound x).trans hj,
    fun z x => ((hjet z).first x).trans (div_le_div_of_nonneg_right hj G.pos.le),
    fun z x => ((hjet z).second x).trans (div_le_div_of_nonneg_right hj (sq_nonneg _))⟩
    (fun z => hu.trans (hz z).1)
  · intro s z w hz hw'
    have he := grid_support hm hw ht hc hz
    have he' := grid_support hm hw ht hc hw'
    exact slot_unique hk he.2.1 he.2.2 he'.2.1 he'.2.2
  · intro z
    rw [abs_of_pos (B.positive.trans (hz z).1)]
    exact (hz z).2.le.trans hl
  intro z x hx
  rw [abs_sub_comm]
  exact (grid_support hm hw ht hc hx).1.trans (mul_le_mul_of_nonneg_right hτ G.pos.le)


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

theorem grid_partition [Fintype (Inlet.Fibre p t)]
    (hm : ∀ i, GridMask I f θ B K i (Φ i) D) (hk : K ⊆ Ioo B.low B.high)
    (hs : fullTrace f θ p.u s ∈ K) :
    (∑ i, Φ i s) = fullTrace f θ I.φ s := by
  obtain ⟨i,hi⟩ := B.cover _ (hk hs) (label f θ s) rfl
  rw [Finset.sum_eq_single i]
  · exact (hm i).ident _ hs hi.symm
  · intro j _ hj
    by_contra hn
    exact hj (B.distinct _ (hk hs)
      (((hm j).support _ hs (subset_tsupport _ hn)).symm.trans hi.symm))
  simp

theorem grid_wall [Fintype (Inlet.Fibre p t)]
    (hm : ∀ i, GridMask I f θ B K i (Φ i) D) (hk : K ⊆ Ioo B.low B.high)
    (hw : ShapeJet χ τ N) (ht : τ < Real.pi) (G : LevelGrid K₀ K h) (β : ℤ → ℝ) :
    fullTrace f θ (fun s => I.φ s * gridMultiplier G χ β (p.u s)) =
      Calibration.wall (gridAmplitude (G := G) f θ p χ Φ β) := by
  funext s
  change fullTrace f θ I.φ s * gridMultiplier G χ β (fullTrace f θ p.u s) = _
  rw [Calibration.wall,Fintype.sum_prod_type,Finset.sum_comm,gridMultiplier,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ = ∑ i, β k * Φ i s * tileWindow χ h (meshLevel h k) (fullTrace f θ p.u s)
  rw [← Finset.sum_mul,← Finset.mul_sum]
  by_cases hn : tileWindow χ h (meshLevel h k) (fullTrace f θ p.u s) = 0
  · simp [hn]
  rw [grid_partition hm hk (G.keep _ k.property (grid_cell hw G.pos ht hn))]
  ring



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

theorem grid_labels (a : Aligned f c θ) (hθ : 0 < θ) (hL : θ+c.L < L)
    (hk : K ⊆ Ioo B.low B.high) (hm : ∀ i, GridMask I f θ B K i (Φ i) D)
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


end

end SingleControl.SignedRealization
