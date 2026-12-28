module
public import SingleControl.SignedGridWall
public import SingleControl.CollarBounds
public import SingleControl.CollarTranslate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Arclength cells, exact selected tags and support of the target -/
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


def gridRegion (θ : ℝ) (B : Inlet.Band p t) (C : Inlet.Fibre p t → Prop)
    (z : GridSlot p t G) := {s | C z.1 ∧ s ∈ cellRegion θ B h z.1 z.2}

theorem grid_selected (hz : C z.1) :
    gridRegion θ B C z = cellRegion θ B h z.1 z.2 := by
  ext s; simp only [gridRegion,mem_ofPred_eq,hz,true_and]

theorem grid_rejected (hz : ¬ C z.1) : gridRegion θ B C z = ∅ := by
  ext s; simp [gridRegion,hz]

theorem grid_locate (a : Aligned f c θ) (hk : K ⊆ Ioo B.low B.high)
    (hs : s ∈ cellRegion θ B h z.1 z.2) :
    fullTrace f θ p.u s ∈ meshCell h z.2 ∧
      label f θ s = B.a z.1 (fullTrace f θ p.u s) := by
  obtain ⟨v,hv,rfl⟩ := hs
  have hq := hk (G.keep _ z.2.property hv)
  rw [branch_value a hq,branch_label a hq]
  exact ⟨hv,rfl⟩

theorem grid_disjoint (a : Aligned f c θ) (hk : K ⊆ Ioo B.low B.high)
    (hz : s ∈ cellRegion θ B h z.1 z.2) (hw : s ∈ cellRegion θ B h w.1 w.2) : z = w := by
  obtain ⟨hz₁,hz₂⟩ := grid_locate (z := z) a hk hz
  obtain ⟨hw₁,hw₂⟩ := grid_locate (z := w) a hk hw
  exact slot_unique hk hz₁ hz₂ hw₁ hw₂

open scoped Classical in
def gridTag (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (C : Inlet.Fibre p t → Prop)
    (G : LevelGrid K₀ K h) (s : ℝ) :=
  if hs : ∃ z : GridSlot p t G, s ∈ gridRegion θ B C z then
    1 / cellSlope f θ B h hs.choose.1 hs.choose.2 else 0

theorem grid_tag (a : Aligned f c θ) (hk : K ⊆ Ioo B.low B.high)
    (hs : s ∈ cellRegion θ B h z.1 z.2) :
    (C z.1 → gridTag f θ B C G s = 1 / cellSlope f θ B h z.1 z.2) ∧
    (¬ C z.1 → gridTag f θ B C G s = 0) := by
  classical
  unfold gridTag
  split
  · rename_i h
    have hz := h.choose_spec
    have he := grid_disjoint (z := z) (w := h.choose) a hk hs hz.2
    rw [he]
    exact ⟨fun _ => rfl,fun hn => (hn hz.1).elim⟩
  rename_i h
  exact ⟨fun hc => (h ⟨z,hc,hs⟩).elim,fun _ => rfl⟩

theorem grid_off (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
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

end SingleControl.Signed
