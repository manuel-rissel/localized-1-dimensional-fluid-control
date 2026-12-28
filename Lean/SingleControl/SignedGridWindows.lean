module
public import SingleControl.SignedGridAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform calibration windows and the smooth scalar multiplier -/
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


theorem grid_windows (a : Aligned f c θ) (hV : InletFlux p V)
    (hm : ∀ i, GridMask f θ B K i (Φ i) D) (hk : K ⊆ Ioo B.low B.high)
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

def gridMultiplier (G : LevelGrid K₀ K h) (χ : ℝ → ℝ) (β : ℤ → ℝ) (v : ℝ) :=
  ∑ k : ↥G.cells, β k * tileWindow χ h (meshLevel h k) v

theorem grid_smooth (G : LevelGrid K₀ K h) (hw : ShapeJet χ τ N) (β : ℤ → ℝ) :
    ContDiff ℝ ∞ (gridMultiplier G χ β) := by
  refine ContDiff.sum (fun i _ => contDiff_const.mul ?_)
  exact hw.jet.smooth.comp ((contDiff_id.sub contDiff_const).div_const h)

theorem grid_bound (hw : ShapeJet χ τ N) (ht : τ < Real.pi)
    (hb : ∀ k ∈ G.cells, |O| * |β k| ≤ 1) (v : ℝ) :
    O * |gridMultiplier G χ β v| ≤ 1 := by
  unfold gridMultiplier
  by_cases he : ∃ k : ↥G.cells, tileWindow χ h (meshLevel h k) v ≠ 0
  · obtain ⟨k,hk⟩ := he
    rw [Finset.sum_eq_single k]
    · rw [abs_mul]
      have hr : |tileWindow χ h (meshLevel h k) v| ≤ 1 := by
        rw [tileWindow,abs_of_nonneg (hw.range _).1]
        exact (hw.range _).2
      exact (mul_le_mul_of_nonneg_right (le_abs_self O)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans (by
          rw [← mul_assoc]
          exact (mul_le_of_le_one_right
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hr).trans (hb _ k.property))
    · intro i _ hi
      apply mul_eq_zero_of_right
      by_contra hn
      exact hi (Subtype.ext (((cell_iff G.pos).mp (grid_cell hw G.pos ht hn)).symm.trans
        ((cell_iff G.pos).mp (grid_cell hw G.pos ht hk))))
    simp
  push Not at he
  simp [he]

end SingleControl.Signed
