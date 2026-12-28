module
public import SingleControl.ConeTracePatch
public import SingleControl.ConeInlet
public import Planar.ArcProof

/-! # Tangential trace estimates on the two physical arcs -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {u : Plane → Vec} {Y : Plane → Plane}
  {j : H1 Ω} {M : ℝ}
open Planar.ArcControl
variable {c : Arcs Ω Γ}

theorem inlet_labels (c : Arcs Ω Γ) (f : ℝ → ℝ) :
    (∫ y in Ioo 0 c.L, f y) = c.L * ∫ y in Ioo (1:ℝ) 2, f (c.inletPos y) := by
  rw [← integral_indicator measurableSet_Ioo,← integral_const_mul,
    ← Densities.integral_affine _ 0 1 c.pos,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with y
  simp only [zero_add]
  change c.L * (Ioo 0 c.L).indicator f (c.inletPos y) = _
  by_cases h : y ∈ Ioo (1:ℝ) 2
  · rw [indicator_of_mem h,indicator_of_mem (c.inlet_iff.mpr h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (mt c.inlet_iff.mp h),mul_zero]

theorem outlet_labels (c : Arcs Ω Γ) (f : ℝ → ℝ) :
    (∫ y in Ioo c.d c.e, f y) = (c.e-c.d) * ∫ y in Ioo (3:ℝ) 4, f (c.outletPos y) := by
  rw [← integral_indicator measurableSet_Ioo,← integral_const_mul,
    ← Densities.integral_affine _ c.d 3 (sub_pos.mpr c.length_pos),
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with y
  change (c.e-c.d) * (Ioo c.d c.e).indicator f (c.outletPos y) = _
  by_cases h : y ∈ Ioo (3:ℝ) 4
  · rw [indicator_of_mem h,indicator_of_mem (c.outlet_iff.mpr h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (mt c.outlet_iff.mp h),mul_zero]

theorem arc_trace (h : Domain Ω Γ) (c : Arcs Ω Γ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : H1 Ω) (u : Plane → Vec), ContDiff ℝ ∞ u →
        ⇑(j.val 0) =ᵐ[volume.restrict Ω] u →
        (∫ y in region c, ‖u (c.ξ y)‖^2) ≤ C * ‖j‖^2 := by
  obtain ⟨d,hd⟩ := c.aligned_chart h
  obtain ⟨C,hC,hb⟩ := chart_trace (domain_whole_wall h) hd.oriented hd.embedded.1
  have hp := sub_pos.mpr c.length_pos
  refine ⟨(c.L + (c.e-c.d))*C,mul_nonneg (add_nonneg c.pos.le hp.le) hC,?_⟩
  intro j u hu he
  let a (y : ℝ) := ‖u (d.ξ y)‖^2
  have hi : IntegrableOn a (Icc (1:ℝ) 4) :=
    (((hu.continuous.comp_continuousOn hd.embedded.1).norm.pow 2).mono
      (Icc_subset_Icc (by norm_num) (by norm_num))).integrableOn_compact isCompact_Icc
  have sub {s : Set ℝ} (hs : s ⊆ Icc (1:ℝ) 4) :
      (∫ y in s, a y) ≤ C * ‖j‖^2 :=
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hs)).trans (hb j u hu he)
  have hc : Continuous (fun y => ‖u (c.ξ y)‖^2) :=
    (hu.continuous.comp c.smooth.continuous).norm.pow 2
  have hdj : Disjoint (Ioo (0:ℝ) c.L) (Ioo c.d c.e) :=
    disjoint_left.mpr fun _ hx hy => c.gap.not_ge (hy.1.trans hx.2).le
  rw [Planar.ArcControl.region,setIntegral_union hdj measurableSet_Ioo
    ((hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    ((hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self),
    inlet_labels,outlet_labels,mul_assoc,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.pos.le)
    (mul_le_mul_of_nonneg_left ?_ hp.le)
  · refine le_trans (le_of_eq ?_) (sub (s := Ioo (1:ℝ) 2)
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num))))
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro y hy
    simp only [a,hd.inlet y (Ioo_subset_Icc_self hy)]
  · refine le_trans (le_of_eq ?_) (sub (s := Ioo (3:ℝ) 4)
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)))
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro y hy
    simp only [a,hd.outlet y (Ioo_subset_Icc_self hy)]
end SingleControl.Cone.Rough
