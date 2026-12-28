module
public import Boundary.LocalRegularity
public import Boundary.Conjugate

/-!
# Integration along parallel segments

A primitive whose differential extends smoothly to the wall can be
recovered from values in the fluid and a segment integral.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Spatial Set Metric MeasureTheory Filter
open scoped Topology

theorem segment_integral {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (v : Plane) :
    ContDiff ℝ 1 (fun y : Plane => ∫ t in (0:ℝ)..1, f (y + t • v)) := by
  let F (y : Plane) (t : ℝ) := f (y + t • v)
  let D (y : Plane) (t : ℝ) := fderiv ℝ f (y + t • v)
  have hc : Continuous D.uncurry :=
    (hf.continuous_fderiv (by simp)).comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have hF (y : Plane) : Continuous (F y) := hf.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun y => ∫ t in (0:ℝ)..1, D y t,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1,?_⟩
  intro x
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  have hm : closedBall x 1 ∈ 𝓝 x := closedBall_mem_nhds x one_pos
  have hd (y : Plane) (t : ℝ) : HasFDerivAt (fun z => F z t) (D y t) y := by
    exact ((hf.differentiable (by simp) _).hasFDerivAt).comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).add_const (t • v))
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D) hm ?_
    ((hF x).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_ ?_ (integrable_const C) ?_
  · exact Eventually.of_forall fun y => (hF y).aestronglyMeasurable
  · exact (hc.comp (continuous_const (y := x) |>.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    exact hC (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩
  · exact Eventually.of_forall fun t y _ => hd y t

variable {Ω : Set Plane} {H : Plane → ℝ} {D : Plane → Plane →L[ℝ] ℝ}

theorem recover_primitive (hd : ∀ y ∈ Ω, HasFDerivAt H (D y) y)
    (hc : Continuous D) {y v : Plane} (h : ∀ t ∈ Icc (0:ℝ) 1, y + t • v ∈ Ω) :
    H (y + v) - (∫ t in (0:ℝ)..1, D (y + t • v) v) = H y := by
  have ht : Continuous (fun t : ℝ => D (y + t • v) v) :=
    (hc.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have ha (t : ℝ) (h₁ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => H (y + s • v)) (D (y + t • v) v) t := by
    have hline : HasDerivAt (fun s : ℝ => y + s • v) v t := by
      have hl := (hasDerivAt_const t y).add ((hasDerivAt_id' t).smul_const v)
      rw [one_smul,zero_add] at hl
      exact hl
    rw [uIcc_of_le zero_le_one] at h₁
    exact (hd _ (h t h₁)).comp_hasDerivAt t hline
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt ha (ht.intervalIntegrable 0 1)]
  simp

end LocalizedBoundary
