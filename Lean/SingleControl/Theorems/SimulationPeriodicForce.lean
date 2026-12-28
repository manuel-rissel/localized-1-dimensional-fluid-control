module
public import SingleControl.Theorems.SimulationForce

/-! # Smooth periodic comparison curves with their exact balancing forces -/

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

open FlowAnalysis.GlobalBackgroundEvolution (timeDerivative timeDerivative_contDiff timeDerivative_periodic)
open PhysicalTranslatedControl (laplacianField transportField)
open ViscousProfiles (viscousSobolev projection_viscousSobolev)

def family (hu : Joint u) : CanonicalLinearizedProjection.Family :=
  ⟨fun r => (u r).val,hu,fun r => periodic (u r)⟩

def slope (hu : Joint u) (r : ℝ) : SmoothField :=
  ⟨timeDerivative (family hu).value r,timeDerivative_contDiff _ hu r,
    timeDerivative_periodic _ hu (family hu).periodic r⟩

def balance (ν : ℝ) (hu : Joint u) (r : ℝ) : SmoothField :=
  slope hu r + ν • laplacianField (u r) + transportField (u r) (u r)

theorem balance_joint (ν : ℝ) (hu : Joint u) : Joint (balance ν hu) :=
  force_joint ν hu

theorem physical_continuous (hu : Joint u) : Continuous (fun t => physical (u t)) := by
  simp_rw [← realization_realize 0]
  exact (realization 0).continuous.comp
    (LinearizedProjectionEvolution.realization_contDiff (family hu) 0).continuous

/-- Solenoidality of the time derivative at both endpoints follows by
uniqueness of the derivative on the closed interval. -/
theorem derivative (hu : Joint u) (hst : s < t)
    (hs : ∀ r ∈ Icc s t, u r ∈ solenoidalFields) (hv : v ∈ Icc s t) (ν : ℝ) :
    HasDerivAt (fun z => realize 0 (u z)) (rhs 0 ν (u v) (balance ν hu v)) v := by
  let P := (projection ((0:ℕ):ℝ)).restrictScalars ℝ
  have hd : HasDerivAt (fun z => realize 0 (u z)) (realize 0 (slope hu v)) v :=
    LinearizedProjectionEvolution.realization_hasDerivAt (family hu) 0 v
  have hp : HasDerivWithinAt (fun z => realize 0 (u z)) (P (realize 0 (slope hu v))) (Icc s t) v :=
    (P.hasFDerivAt.comp_hasDerivAt v hd).hasDerivWithinAt.congr_of_mem
      (fun r hr => (projection_realize 0 _ (hs r hr)).symm) hv
  have huniq := (uniqueDiffOn_Icc hst).uniqueDiffWithinAt hv
  have hproj : projection ((0:ℕ):ℝ) (realize 0 (slope hu v)) = realize 0 (slope hu v) :=
    (hp.derivWithin huniq).symm.trans (hd.hasDerivWithinAt.derivWithin huniq)
  have hν : projection ((0:ℕ):ℝ) (ν • realize 0 (laplacianField (u v))) =
      ν • projection ((0:ℕ):ℝ) (realize 0 (laplacianField (u v))) := P.map_smul _ _
  have hl : projection ((0:ℕ):ℝ) (realize 0 (laplacianField (u v))) =
      viscousSobolev 0 (u v) (smooth _) (periodic _) :=
    projection_viscousSobolev 0 (u v) (smooth _) (periodic _) (hs v hv)
  have he : rhs 0 ν (u v) (balance ν hu v) = realize 0 (slope hu v) := by
    simp only [rhs,balance,map_add,map_smul,hproj,hν,hl]
    change _ + PhysicalQuadratic.selfConvection 0 (u v) (smooth _) (periodic _) - _ - _ = _
    abel
  rw [he]
  exact hd

theorem comparator (ν : ℝ) (hu : Joint u) (hst : s < t)
    (hs : ∀ r ∈ Icc s t, u r ∈ solenoidalFields) :
    JumpEnergy.Periodic.Comparator ν (t-s) (fun r => u (s+r))
      (fun r => balance ν hu (s+r)) (fun r => magnitude unitCell hu (s+r)) := by
  have hi (r : ℝ) (hr : r ∈ Icc 0 (t-s)) : s+r ∈ Icc s t :=
    ⟨le_add_of_nonneg_right hr.1,by linarith only [hr.2]⟩
  refine ⟨fun r hr => hs _ (hi r hr),?_,?_,?_,fun r => norm_nonneg (gradient unitCell (slice hu (s+r))),?_⟩
  · intro r hr
    simpa only [Function.comp_def,one_smul] using
      (derivative hu hst hs (hi r hr) ν).scomp r ((hasDerivAt_id' r).const_add s)
  · exact ((physical_continuous (balance_joint ν hu)).comp
      (continuous_const.add continuous_id)).continuousOn
  · exact ((gradient_continuous unitCell hu).comp
      (continuous_const.add continuous_id)).continuousOn
  · exact fun r _ x hx => (gradient unitCell (slice hu (s+r))).norm_coe_le_norm ⟨x,hx⟩

end SingleControl.Theorems.Simulation.Periodic
