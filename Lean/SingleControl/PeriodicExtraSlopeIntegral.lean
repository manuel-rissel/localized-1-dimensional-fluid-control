module
public import SingleControl.PeriodicExtraSlopeSample

/-! # Continuity of primitive evaluation in the L² time topology -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev TorusSobolev
open PhysicalControlReachability (rhs)
open PhysicalDriftLipschitz (stokes convection)
open PhysicalTranslatedControl (transportField)
open PhysicalSobolevLowering (lowerNat_norm_le lowerNat_realize)
open ControlFoundations.ForcedHighCauchy (interaction_bound convectionBound convectionBound_nonneg)
open ControlFoundations.SobolevObservations (H forget)
open ControlFoundations.PhysicalObservations (physical realization realization_realize)
open ControlFoundations.EnergyApproximation (velocity drive)
open SingleControl.PeriodicQuantitative
open SingleControl.TorusEvolution (Path)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j k : ℕ} {ν T b M : ℝ}

open scoped ENNReal
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {t : ℝ}
local notation "τ" => volume.restrict (Icc b T)

omit [NormedSpace ℝ X] in
theorem slope_lone (F G : Path X b T) :
    (∫ s, ‖F s - G s‖ ∂τ) ≤ dist F G * √((τ).real univ) := by
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := τ)
    (f := fun s => ‖F s - G s‖) (g := fun _ => (1:ℝ))
    Real.HolderConjugate.two_two (.of_forall fun _ => norm_nonneg _)
    (.of_forall fun _ => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat,Pi.sub_apply] using ((Lp.memLp F).sub (Lp.memLp G)).norm)
    (memLp_const _)
  have hh : (∫ s, ‖F s - G s‖ ∂τ) ≤ √(∫ s, ‖F s - G s‖^2 ∂τ) * √((τ).real univ) := by
    simpa [Real.rpow_two,one_div,Real.sqrt_eq_rpow] using he
  rwa [← TorusEvolution.dist_sq,Real.sqrt_sq dist_nonneg] at hh

theorem slope_prefix (F G : Path X b T) (ht : t ∈ Icc b T) :
    dist (∫ s in b..t, F s) (∫ s in b..t, G s) ≤ dist F G * √((τ).real univ) := by
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hi (x : Path X b T) := (Lp.memLp x).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hm := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Ioc b t ⊆ Icc b T from Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  rw [dist_eq_norm,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
    ← integral_sub ((hi F).mono_measure hm) ((hi G).mono_measure hm)]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (slope_lone F G))
  exact integral_mono_measure hm (.of_forall fun _ => norm_nonneg _) ((hi F).sub (hi G)).norm

theorem slope_integrals {F : ℕ → Path X b T} {G : Path X b T}
    (h : Tendsto F atTop (𝓝 G)) (ht : t ∈ Icc b T) :
    Tendsto (fun n => ∫ s in b..t, F n s) atTop (𝓝 (∫ s in b..t, G s)) := by
  have hh := (tendsto_iff_dist_tendsto_zero.mp h).mul_const √((τ).real univ)
  rw [zero_mul] at hh
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => slope_prefix (F n) G ht) hh)

end SingleControl.PeriodicExtra
