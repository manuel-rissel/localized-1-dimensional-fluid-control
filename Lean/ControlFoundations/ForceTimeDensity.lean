module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.TimeDensity
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Smooth temporal approximation of arbitrary square-integrable inputs

A bounded continuous approximation precedes the cutoff and smoothing
argument. Thus the original input needs neither boundedness nor
one-sided limits at the ends of the interval.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForceTimeDensity

open Set Filter MeasureTheory FlowAnalysis PhysicalActuatorCoefficients
open scoped ENNReal

theorem approx {T : ℝ} (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ d : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) d ∧ tsupport d ⊆ Ioo 0 T ∧
      eLpNorm (d-f) 2 (volume.restrict (Icc 0 T)) ≤ ε := by
  have he : 0 < ε/2 := ENNReal.div_pos hε (by norm_num)
  obtain ⟨r,hr,hr',hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  have hrp := ENNReal.ofReal_pos.mp hr'
  obtain ⟨g,hg,_⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) he.ne'
  let c : ℝ → Fin 1 → ℝ := fun t _ => g t
  have hc : Continuous c := continuous_pi (fun _ => g.continuous)
  have ha : IsAdmissible T ∅ c := by
    refine ⟨hc.stronglyMeasurable,⟨‖g‖,norm_nonneg _,fun t _ => ?_⟩,
      fun t _ => hc.continuousAt,fun _ => ?_⟩
    · exact g.norm_coe_le_norm t
    · exact memLp_top_of_bound g.continuous.aestronglyMeasurable ‖g‖
        (Eventually.of_forall g.norm_coe_le_norm)
  obtain ⟨u,hu,hs,hint,herr⟩ := TimeDensity.exists_smooth ha (sq_pos_of_pos hrp)
  let d := fun t => u t 0
  have hd : ContDiff ℝ (⊤ : ℕ∞) d := contDiff_pi.mp hu 0
  refine ⟨d,hd,(tsupport_comp_subset (g := fun x : Fin 1 → ℝ => x 0) rfl u).trans hs,?_⟩
  let μ := volume.restrict (Icc 0 T)
  have huc : MemLp (u-c) 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      (hu.continuous.sub hc).aestronglyMeasurable).mpr hint
  have hnorm : eLpNorm (u-c) 2 μ ≤ ε / 2 := by
    rw [huc.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    apply le_trans _ hrε.le
    apply ENNReal.ofReal_le_ofReal
    norm_num [Real.rpow_two,← one_div,← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨hr,herr.le⟩
  have hdg : eLpNorm (d-⇑g) 2 μ ≤ ε/2 := by
    refine (eLpNorm_mono (hd.continuous.sub g.continuous).aestronglyMeasurable
      (fun t => norm_le_pi_norm ((u-c) t) (0 : Fin 1))).trans hnorm
  rw [show d - f = (d - ⇑g) - (f - ⇑g) by abel]
  exact (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
    ((add_le_add hdg hg).trans_eq (ENNReal.add_halves _))

end ControlFoundations.ForceTimeDensity
