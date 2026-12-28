module
public import SingleControl.CalibrationLimit
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Retention of the essential supremum in weak packet limits -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff
variable {L C : ℝ}

/-- The pointwise wall bound, as a subset of the physical L² space. -/
def essentialBall (L C : ℝ) : Set (Wall L) :=
  {u | ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) L), |u t| ≤ C}

theorem essentialBall_closed (L C : ℝ) : IsClosed (essentialBall L C) := by
  apply IsSeqClosed.isClosed
  intro u v hu h
  obtain ⟨p,_,hp⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have hs (i : ℕ) : ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) L), |u i t| ≤ C := hu i
  filter_upwards [ae_all_iff.mpr hs,hp] with t ht hv
  exact le_of_tendsto' hv.abs (fun n => ht (p n))

theorem essentialBall_convex (L C : ℝ) : Convex ℝ (essentialBall L C) := by
  intro x hx y hy a b ha hb hab
  unfold essentialBall at *
  simp only [mem_ofPred_eq] at hx hy ⊢
  filter_upwards [hx,hy,Lp.coeFn_add (a • x) (b • y),Lp.coeFn_smul a x,
    Lp.coeFn_smul b y] with t hxt hyt h₁ h₂ h₃
  rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hxt ha)
    (mul_le_mul_of_nonneg_left hyt hb)).trans_eq (by rw [← add_mul,hab,one_mul])

theorem essentialBall_weak {w : ℕ → Wall L} {e : Wall L}
    (hw : ∀ᶠ n in atTop, w n ∈ essentialBall L C)
    (he : ∀ v : Wall L, Tendsto (fun n => ⟪w n,v⟫_ℝ) atTop (𝓝 ⟪e,v⟫_ℝ)) :
    e ∈ essentialBall L C := by
  by_contra h
  obtain ⟨f,r,hf,hr⟩ := geometric_hahn_banach_closed_point
    (essentialBall_convex L C) (essentialBall_closed L C) h
  obtain ⟨z,rfl⟩ := (InnerProductSpace.toDual ℝ (Wall L)).surjective f
  apply hr.not_ge
  apply le_of_tendsto (show Tendsto (fun n => InnerProductSpace.toDual ℝ (Wall L) z (w n))
      atTop (𝓝 (InnerProductSpace.toDual ℝ (Wall L) z e)) from by
    simpa only [InnerProductSpace.toDual_apply_apply,real_inner_comm z] using he z)
  exact hw.mono fun n hn => (hf (w n) hn).le

/-- Full weak convergence against the whole L² wall, including tests not
arising as Neumann traces. -/
theorem wall_weak_subsequence (w : ℕ → Wall L) (hb : ∀ᶠ i in atTop, ‖w i‖ ≤ C) :
    ∃ (e : Wall L) (p : ℕ → ℕ), StrictMono p ∧ ‖e‖ ≤ C ∧
      ∀ v : Wall L, Tendsto (fun i => ⟪w (p i),v⟫_ℝ) atTop (𝓝 ⟪e,v⟫_ℝ) := by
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
  intro a
  rw [← InnerProductSpace.toDual_apply_apply]
  change Tendsto _ _ (𝓝 (R e a))
  rw [he]
  exact ((WeakDual.eval_continuous a).tendsto g).comp h

end SingleControl.Calibration
