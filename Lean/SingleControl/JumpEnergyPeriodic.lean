module
public import SingleControl.JumpEnergyProjection

/-! # Sharp comparison for periodic energy solutions with L² body force -/
@[expose] public noncomputable section
namespace SingleControl.JumpEnergy.Periodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open PhysicalEnergy PhysicalStress PhysicalControlReachability PhysicalDifferenceEnergy
open PhysicalQuadratic ViscousProfiles CoreTransportSobolev
open PhysicalPhaseSpace (solenoidalFields)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open PhysicalObservations (realization physical)
open PhysicalForcedReference (Reference)
open EnergyApproximation (velocity)
open scoped InnerProductSpace Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {ν T M t : ℝ} {u v : SmoothField}

open UniformPeriodic (Input)
open EnergyApproximation (drive memLp_family)
open ForceProjection (project)
variable {Y G : ℝ → SmoothField} {m : ℝ → ℝ} {F U : ℝ → L2} {x : L2}

theorem periodic_bound (hν : 0 < ν) (hT : 0 < T)
    (b : Comparator (ν/period^2) T Y G m) (hf : Input T F) (a : Solution ν T x F U)
    (ht : t ∈ Icc 0 T) :
    ‖U t - physical (Y t)‖ ≤ Real.exp (∫ s in (0:ℝ)..T, m s) *
      (‖x - physical (Y 0)‖ + ∫ s in (0:ℝ)..T, ‖project (F s - physical (G s))‖) := by
  obtain ⟨w⟩ := hf.smooth hν hT a
  have hl := ((w.energy.tendsto_at ht).sub_const (physical (Y t))).norm
  have hr := (w.initial.sub_const (physical (Y 0))).norm
  have hg : MemLp (fun t => physical (G t)) 2 (volume.restrict (Icc 0 T)) := b.force.memLp_of_subset_isCompact (p := 2)
    isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hd := integral_limit hT.le (project.restrictScalars ℝ)
    (P := fun n => drive (w.v n)) hf.lp hg (fun n => memLp_family T _) w.drives
  exact le_of_tendsto_of_tendsto hl ((hr.add hd).const_mul (Real.exp (∫ s in (0:ℝ)..T, m s)))
    (Eventually.of_forall fun n => smooth_norm hν.le (w.v n) b ht)

theorem periodic_interval (hν : 0 < ν) (hT : 0 < T)
    (b : Comparator (ν/period^2) T Y G m) (hf : Input T F) (a : Solution ν T x F U) :
    Chain L2 (x - physical (Y 0)) (U T - physical (Y T)) (∫ s in (0:ℝ)..T, m s)
      (∫ s in (0:ℝ)..T, ‖project (F s - physical (G s))‖)
      0 ((fun s => U s - physical (Y s)) '' Icc 0 T) := by
  refine Chain.interval _ _ _ _ _
    (intervalIntegral.integral_nonneg hT.le (fun s _ => b.nonnegative s))
    (intervalIntegral.integral_nonneg hT.le (fun _ _ => norm_nonneg _))
    ⟨0,left_mem_Icc.mpr hT.le,by simp only [a.initial]⟩ ⟨T,right_mem_Icc.mpr hT.le,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  exact periodic_bound hν hT b hf a ht

end SingleControl.JumpEnergy.Periodic

