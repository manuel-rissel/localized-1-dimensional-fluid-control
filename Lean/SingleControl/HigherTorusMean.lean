module
public import SingleControl.HigherTorusLaw

/-! The inhomogeneous term contributed by a constant velocity is the curl
of a smooth solenoidal velocity of zero spatial mean. -/

@[expose] public noncomputable section
namespace SingleControl.HigherTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic realize_injective)
open PhysicalPhaseSpace (solenoidalFields smoothStates)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open CoreTransportSobolev (projectedMixed)
open SingleControl.Energy.Torus
open CanonicalLinearizedProjection (Family)
open Planar.Linearised
open scoped Topology ContDiff InnerProductSpace Interval
attribute [local irreducible] TorusSobolev.HasOrder
variable {F : Family} {Y Z W : ℝ → SmoothField} {v : SmoothField}
  {S a b t : ℝ} {M : ℝ → ℝ}
local notation "I" => Time S

open ForcedEvolution (phase phase_complete)
open UniformPeriodic (X state view)

open ControlFoundations.Registry
open Planar.Linearised.Periodic
open Planar.Linearised.Periodic.Return
open PhysicalObservations (representativeField lift_representativeField)
open AutonomousVorticityEvolution (constantField)
open AutonomousVorticityInvariants (constantField_divergence)
open GlobalVectorCalculus (planarCurl)
open LinearizedVorticityOperator (mixed realize_mixed)
open RealSmoothSobolev (ofSmooth)
variable (A : Operators S (background Y))
open PhysicalObservations (physical physical_sub realization realization_realize toL2_representativeField)
open PhysicalMeanZeroDensity (meanPlane meanPlane_continuous meanPlane_realize constantRealization)
open Planar.Extras.TorusCurl (K)
open UniformPeriodic (forget forget_realize)
variable {U : Kernel S X}
open LinearizedVorticityOperator (mixed_divergence mixed_mean_zero)

theorem drift_curl (t : I) (hy : Y t ∈ solenoidalFields) (c : Plane) :
    drift A c t = -curlMap (realize 1 (mixed (Y t) (constantField c))) := by
  apply Lp.ext
  filter_upwards [drift_ae A c t,curlMap_mixed (Y t) (constantField c) hy
    (constantField_divergence c),Lp.coeFn_neg
      (curlMap (realize 1 (mixed (Y t) (constantField c))))] with q hd hm hn
  rw [hn,Pi.neg_apply,hm,hd,constant_curl,rep_value (constantField c)]
  simp only [fderiv_zero,Pi.zero_apply,zero_apply,zero_add]
  rfl

theorem drift_zero_mean (t : I) (hy : Y t ∈ solenoidalFields) (c : Plane) :
    (∫ q, drift A c t q ∂haar) = 0 := by
  let v := mixed (Y t) (constantField c)
  have hv : v ∈ solenoidalFields := mixed_divergence _ _
  have hm : physicalMean v = 0 := mixed_mean_zero _ _ hy (constantField_divergence c)
  let x : UnitPhase := ⟨_,phase_mem v hv hm⟩
  rw [← average_eq,drift_curl A t hy,← curl_smooth v x rfl,map_neg,
    Periodic.H1.average_curl,neg_zero]

end SingleControl.HigherTorus
