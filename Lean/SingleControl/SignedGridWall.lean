module
public import SingleControl.SignedGridWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A common level multiplier on all branches, selected and unselected -/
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


theorem grid_partition [Fintype (Inlet.Fibre p t)]
    (hm : ∀ i, GridMask f θ B K i (Φ i) D) (hk : K ⊆ Ioo B.low B.high)
    (hs : fullTrace f θ p.u s ∈ K) :
    (∑ i, Φ i s) = fullTrace f θ p.u s := by
  obtain ⟨i,hi⟩ := B.cover _ (hk hs) (label f θ s) rfl
  rw [Finset.sum_eq_single i]
  · exact (hm i).ident _ hs hi.symm
  · intro j _ hj
    by_contra hn
    exact hj (B.distinct _ (hk hs)
      (((hm j).support _ hs (subset_tsupport _ hn)).symm.trans hi.symm))
  simp

theorem grid_wall [Fintype (Inlet.Fibre p t)]
    (hm : ∀ i, GridMask f θ B K i (Φ i) D) (hk : K ⊆ Ioo B.low B.high)
    (hw : ShapeJet χ τ N) (ht : τ < Real.pi) (G : LevelGrid K₀ K h) (β : ℤ → ℝ) :
    fullTrace f θ (fun s => p.u s * gridMultiplier G χ β (p.u s)) =
      Calibration.wall (gridAmplitude (G := G) f θ p χ Φ β) := by
  funext s
  change fullTrace f θ p.u s * gridMultiplier G χ β (fullTrace f θ p.u s) = _
  rw [Calibration.wall,Fintype.sum_prod_type,Finset.sum_comm,gridMultiplier,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ = ∑ i, β k * Φ i s * tileWindow χ h (meshLevel h k) (fullTrace f θ p.u s)
  rw [← Finset.sum_mul,← Finset.mul_sum]
  by_cases hn : tileWindow χ h (meshLevel h k) (fullTrace f θ p.u s) = 0
  · simp [hn]
  rw [grid_partition hm hk (G.keep _ k.property (grid_cell hw G.pos ht hn))]
  ring

/-- Choose the gain before the mesh and before the accuracy of the labels. -/
theorem grid_gain (hr : 0 < r) (hR : 0 < R) (O : ℝ) :
    ∃ gain > 0, ∀ y : ℝ, |y| ≤ R^2/r^3/gain → |y| ≤ 1 ∧ |O| * |y| ≤ 1 := by
  let gain := (|O| + 1) * (R^2/r^3)
  have hg : 0 < gain := by unfold gain; positivity
  refine ⟨gain,hg,fun y hy => ?_⟩
  have h : |y| ≤ 1 / (|O|+1) := hy.trans_eq (by unfold gain; field_simp)
  have hh := (le_div_iff₀ (by positivity : 0 < |O|+1)).mp h
  constructor <;> nlinarith [abs_nonneg y,abs_nonneg O]

end SingleControl.Signed
