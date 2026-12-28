module
public import SingleControl.AppendixEstimatesCell

/-! The periodic planar inequality on all real Sobolev velocity fields,
then integrated for L∞ in energy and L² in H¹. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Periodic
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Wall.Kinetic (Fourth ScalarLady scalar_lady Interior fourth_of_integral)
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b C M : ℝ} {Ω Γ : Set Plane}
local notation "μ" => volume.restrict (Icc a b)
open FlowAnalysis RealSmoothSobolev PhysicalSobolevLowering
open PhysicalEnergy (unitCell energyDensity physicalL2_norm_sq)
attribute [local irreducible] TorusSobolev.HasOrder
local notation "U" => volume.restrict unitCell
open LadyzhenskayaEnergyComparison (constant constant_nonneg)
open PhysicalLadyzhenskaya (gradientEnergy)

def factor := √(constant * (1 + 2 * (2 * Real.pi)^2))

theorem nonneg : 0 ≤ factor := Real.sqrt_nonneg _

theorem smooth_fourth (v : SmoothField) :
    Fourth unitCell (⇑(sample v)) (factor * ‖sample v‖ * ‖realize 1 v‖) := by
  have hc := constant_nonneg
  have hf := nonneg
  have hs : (fun p => ‖sample v p‖^4) =ᵐ[U] (fun p => energyDensity v p ^ 2) := by
    filter_upwards [sample_square v] with p hp
    rw [← hp,← pow_mul]
  have hi : IntegrableOn (fun p => energyDensity v p ^ 2) unitCell := (((PhysicalEnergy.energyDensity_contDiff
    (RealSmoothSobolev.smooth v)).continuous.pow 2).continuousOn.integrableOn_compact
      (show IsCompact unitCell from isCompact_Icc))
  refine fourth_of_integral (by positivity) (Lp.aestronglyMeasurable _)
    (hi.congr hs.symm) ?_
  rw [integral_congr_ae hs]
  refine (LadyzhenskayaEnergyComparison.interpolation v).trans ?_
  rw [← sample_norm v 0,mul_pow,mul_pow,factor,Real.sq_sqrt (by positivity)]
  have hz := pow_le_pow_left₀ (norm_nonneg _) (sample_bound v) 2
  have hg := ControlFoundations.ForcedEnergyEstimate.gradient_le v
  exact (mul_le_mul_of_nonneg_left (add_le_add hz hg)
    (show 0 ≤ constant * ‖sample v‖^2 by positivity)).trans_eq (by ring)

theorem bound (v : Space 1) :
    Fourth unitCell (⇑(value v)) (factor * ‖value v‖ * ‖v‖) := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (ofSmooth_dense 1 v)
  choose u hu using hx
  have hu : Tendsto (fun n => ofSmooth 1 (u n)) atTop (𝓝 v) := ht.congr (fun n => (hu n).symm)
  have hi : Tendsto (fun n => sample (u n)) atTop (𝓝 (value v)) := by
    simpa only [Function.comp_def,value_smooth] using (value.continuous.tendsto _).comp hu
  let B (w : Space 1) := factor * ‖value w‖ * ‖w‖
  have hc : Continuous (fun w => ENNReal.ofReal (√(B w))) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (show Continuous B by unfold B; fun_prop))
  have he : eLpNorm (⇑(value v)) 4 U ≤ ENNReal.ofReal (√(B v)) := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro c hc'
    have hlim := tendstoInMeasure_of_tendsto_Lp hi
    refine eLpNorm_le_of_tendstoInMeasure ?_ hlim (fun _ => Lp.aestronglyMeasurable _)
    filter_upwards [((hc.tendsto _).comp hu).eventually (gt_mem_nhds hc')] with n hn
    refine le_trans ?_ hn.le
    have h := smooth_fourth (u n)
    rw [← ENNReal.ofReal_toReal h.mem.eLpNorm_lt_top.ne]
    apply ENNReal.ofReal_le_ofReal
    apply Real.le_sqrt_of_sq_le
    change _ ≤ B (ofSmooth 1 (u n))
    rw [show B (ofSmooth 1 (u n)) = factor * ‖sample (u n)‖ * ‖realize 1 (u n)‖ by
      unfold B; rw [value_smooth,norm_ofSmooth] ]
    exact h.bound
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hb
  have hf := nonneg
  refine ⟨he.trans_lt ENNReal.ofReal_lt_top,?_⟩
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hb 2).trans_eq
    (Real.sq_sqrt (by unfold B; positivity))

theorem space_time (v : ℝ → Space 1) (hv : MemLp v 2 μ)
    (hm : ∀ᵐ t ∂μ, ‖value (v t)‖ ≤ M) :
    FourthTime a b (fun t => value (v t)) ((factor*M)^2 * ∫ t in Icc a b, ‖v t‖^2) :=
  integrate_fourth nonneg (value.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    hm hv.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ => bound _)

end SingleControl.AppendixEstimates.Periodic
