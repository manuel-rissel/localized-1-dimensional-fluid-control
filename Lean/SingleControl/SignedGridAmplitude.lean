module
public import SingleControl.SignedGridMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Level windows and disjoint branch amplitudes -/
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


abbrev GridSlot (p : Densities c) (t : ℝ) (G : LevelGrid K₀ K h) :=
  Inlet.Fibre p t × ↥G.cells

def gridHeight (z : GridSlot p t G) := meshLevel h z.2

def gridAmplitude (f : Frame L) (θ : ℝ) (p : Densities c)
    (χ : ℝ → ℝ) (Φ : Inlet.Fibre p t → ℝ → ℝ) (β : ℤ → ℝ)
    (z : GridSlot p t G) (s : ℝ) :=
  β z.2 * Φ z.1 s * tileWindow χ h (gridHeight z) (fullTrace f θ p.u s)

theorem grid_close (hw : ShapeJet χ τ N) (hh : 0 < h) (hc : Continuous φ)
    (hs : s ∈ tsupport (tileWindow χ h u ∘ φ)) :
    |φ s-u| ≤ τ*h := by
  have he := hw.support (tsupport_comp_subset_preimage χ ((hc.sub continuous_const).div_const h) hs)
  have hd : |(φ s-u)/h| ≤ τ := abs_le.mpr he
  rwa [abs_div,abs_of_pos hh,div_le_iff₀ hh] at hd

theorem grid_cell (hw : ShapeJet χ τ N) (hh : 0 < h) (ht : τ < Real.pi)
    (hn : tileWindow χ h (meshLevel h k) v ≠ 0) : v ∈ meshCell h k :=
  near_cell hh ht (grid_close hw hh continuous_id (s := v) (subset_tsupport _ hn))

theorem grid_support (hm : ∀ i, GridMask f θ B K i (Φ i) D)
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

theorem grid_jet (hm : ∀ i, GridMask f θ B K i (Φ i) D)
    (hw : ShapeJet χ τ N) (hf : Jet (fullTrace f θ p.u) 1 A)
    (hb : ∀ k ∈ G.cells, |β k| ≤ 1) (z : GridSlot p t G) :
    Jet (gridAmplitude f θ p χ Φ β z) h (4*(4*1*D)*(N*(A*A+A+1))) := by
  have hj : Jet (fun _ => β z.2) h 1 := by
    refine ⟨contDiff_const,fun _ => hb _ z.2.property,?_,?_⟩
    · intro x; simp [G.pos.le]
    intro x; simp [sq_nonneg]
  exact (hj.mul ((hm z.1).jet.shrink G.pos G.small le_rfl) G.pos).mul
    (hf.window hw.jet G.pos G.small _) G.pos

theorem grid_periodic (hm : ∀ i, GridMask f θ B K i (Φ i) D)
    (z : GridSlot p t G) : Function.Periodic (gridAmplitude f θ p χ Φ β z) L := by
  intro x
  rw [gridAmplitude,gridAmplitude,(hm z.1).periodic x,fullTrace_periodic f θ p.u x]

theorem slot_unique (hk : K ⊆ Ioo B.low B.high)
    {z w : GridSlot p t G}
    (hz : fullTrace f θ p.u s ∈ meshCell h z.2)
    (hz' : label f θ s = B.a z.1 (fullTrace f θ p.u s))
    (hw : fullTrace f θ p.u s ∈ meshCell h w.2)
    (hw' : label f θ s = B.a w.1 (fullTrace f θ p.u s)) :
    z = w :=
  Prod.ext (B.distinct _ (hk (G.keep _ z.2.property hz)) (hz'.symm.trans hw'))
    (Subtype.ext (((cell_iff G.pos).mp hz).symm.trans ((cell_iff G.pos).mp hw)))

end SingleControl.Signed
