module
public import SingleControl.CalibrationConsistency
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Sequential weak limits of the physical packet loads -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff
set_option maxHeartbeats 800000
variable {L δ s d : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {u : Plane → Vec} {ξ : Plane → ℝ} {j : H1 Ω}

variable {B M K A₀ θ h r R : ℝ} {ψ : ℝ → ℝ} {z : Scalar (interior A)} {w : Wall L}
  {dom : Domain (interior A) Γ} {tube : Tube f A E δ}

variable {c : Arcs (interior A) Γ} {y : Cone.Rough.BoundaryData c} {σ : ℝ}

theorem load_subsequence (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    {C : ℝ} (w : ℕ → Wall L) (hb : ∀ᶠ i in atTop, ‖w i‖ ≤ C) :
    ∃ (e : Wall L) (p : ℕ → ℕ), StrictMono p ∧ ‖e‖ ≤ C ∧
      ∀ v, Tendsto (fun i => wallLoad tube dom (w (p i)) v) atTop (𝓝 (wallLoad tube dom e v)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let R := InnerProductSpace.toDual ℝ (Wall L)
  let u (i : ℕ) : WeakDual ℝ (Wall L) := StrongDual.toWeakDual (R (w i))
  have hs := WeakDual.isSeqCompact_closedBall ℝ (Wall L) 0 C
  have hu : ∀ᶠ i in atTop, u i ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (Wall L)) C := by
    filter_upwards [hb] with i hi
    change dist (R (w i)) 0 ≤ C
    rwa [dist_zero_right,R.norm_map]
  obtain ⟨g,hg,p,hp,h⟩ := hs.subseq_of_frequently_in hu.frequently
  let e := R.symm (WeakDual.toStrongDual g)
  have he : R e = WeakDual.toStrongDual g := R.apply_symm_apply _
  refine ⟨e,p,hp,?_,?_⟩
  · change dist (WeakDual.toStrongDual g) 0 ≤ C at hg
    rwa [dist_zero_right,← he,R.norm_map] at hg
  intro v
  let a := readNormal tube dom v
  change Tendsto (fun i => ⟪w (p i),a⟫_ℝ) atTop (𝓝 ⟪e,a⟫_ℝ)
  rw [← InnerProductSpace.toDual_apply_apply]
  change Tendsto _ _ (𝓝 (R e a))
  rw [he]
  exact ((WeakDual.eval_continuous a).tendsto g).comp h

end SingleControl.Calibration
