module
public import SingleControl.Theorems.SimulationPeriodicForce

/-! # A free interval compared to any smooth solenoidal periodic velocity -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Simulation.Periodic
open Set MeasureTheory Auxiliary Auxiliary.Torus
open FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields projection_realize)
open PhysicalControlReachability (rhs)
open PhysicalObservations (physical physical_add physical_sub realization realization_realize)
open PhysicalEnergy (unitCell)
open TorusSobolev (projection)
open UniformPeriodic (X read read_val read_state view view_state dist_view idle idle_end Parameters)
open UniformReturn (space Window)
open Planar.Interior.SmoothReturn (Through)
open ForceProjection (project)
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local instance : CompactSpace unitCell := isCompact_iff_compactSpace.mp isCompact_Icc

variable {u D : ℝ → SmoothField} {s t v ν T l L R W M δ : ℝ}

def defect (q : Parameters l L R T) (hu : Joint u) (t : ℝ) : L2 :=
  project (q.F t - physical (balance (q.ν/period^2) hu t))

theorem distance (x y : X) :
    ordinaryL2Norm (view x - view y) = period^2 * dist x y := by
  rw [ordinaryL2Norm,← dist_eq_norm,dist_view,← mul_assoc,← sq]

theorem physical_read {y : SmoothField} (hy : y ∈ solenoidalFields) :
    physical y = view (read y) := by
  rw [read_state hy,view_state]

theorem free (hl : 0 < l) (q : Parameters l L R T) (hw : Window T s t) (x : X)
    (hu : Joint u) (hs : ∀ z ∈ Icc s t, u z ∈ solenoidalFields) :
    Estimate (∫ z in s..t, magnitude unitCell hu z)
      (∫ z in s..t, ordinaryL2Norm (defect q hu z))
      (period^2 * dist x (read (u s))) (period^2 * dist (idle hl s t q x) (read (u t))) := by
  have hd := sub_pos.mpr hw.2.1
  have hle := hw.2.1.le
  refine ⟨intervalIntegral.integral_nonneg hle (fun v _ =>
    norm_nonneg (gradient unitCell (slice hu v))),
    intervalIntegral.integral_nonneg hle (fun _ _ => mul_nonneg period_pos.le (norm_nonneg _)),?_⟩
  obtain ⟨U,hU,hu'⟩ := idle_end hl hw q x
  have h := JumpEnergy.Periodic.periodic_bound (hl.trans_le q.band.1) hd
    (comparator (q.ν/period^2) hu hw.2.1 hs) (q.input.shift hw) hU (right_mem_Icc.mpr hd.le)
  change ‖U (t-s) - physical (u (s+(t-s)))‖ ≤
    Real.exp (∫ z in (0:ℝ)..t-s, magnitude unitCell hu (s+z)) *
      (‖view x - physical (u (s+0))‖ + ∫ z in (0:ℝ)..t-s, ‖defect q hu (s+z)‖) at h
  rw [hu',add_sub_cancel,add_zero,absolute_time,absolute_time (fun z => ‖defect q hu z‖),
    physical_read (hs _ (right_mem_Icc.mpr hle)), physical_read (hs _ (left_mem_Icc.mpr hle))] at h
  rw [← distance,← distance]
  simp only [ordinaryL2Norm,intervalIntegral.integral_const_mul]
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h period_pos.le

def corrected (u : ℝ → SmoothField) (hd : Joint D) (s t : ℝ) := u t - impulse hd s t

theorem jointly (hu : Joint u) (hd : Joint D) (s : ℝ) : Joint (corrected u hd s) :=
  corrected_joint hu hd s

def residual (q : Parameters l L R T) (hu : Joint u) (D : ℝ → SmoothField) (t : ℝ) : L2 :=
  project (q.F t + physical (D t) - physical (balance (q.ν/period^2) hu t))

theorem residual_integrable (q : Parameters l L R T) (hu : Joint u) (hd : Joint D)
    (hw : Window T s t) : IntegrableOn (residual q hu D) (Icc s t) := by
  let _ : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) T)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hf : IntegrableOn q.F (Icc s t) :=
    (show IntegrableOn q.F (Icc 0 T) volume from q.input.lp.integrable (by norm_num)).mono_set
      (Icc_subset_Icc hw.1 hw.2.2)
  exact project.integrable_comp
    ((hf.add (physical_continuous hd).integrableOn_Icc).sub
      (physical_continuous (balance_joint _ hu)).integrableOn_Icc)

theorem residual_identity (q : Parameters l L R T) (hu : Joint u) (hd : Joint D) (s t : ℝ) :
    defect q (jointly hu hd s) t = residual q hu D t +
      project (physical (Auxiliary.Torus.change (q.ν/period^2) (u t) (impulse hd s t))) := by
  have he : balance (q.ν/period^2) (jointly hu hd s) t =
      balance (q.ν/period^2) hu t - D t -
        Auxiliary.Torus.change (q.ν/period^2) (u t) (impulse hd s t) :=
    Subtype.ext (corrected_force _ hu hd s t)
  rw [defect,residual,he,physical_sub,physical_sub,← map_add]
  congr 1
  abel

end SingleControl.Theorems.Simulation.Periodic
