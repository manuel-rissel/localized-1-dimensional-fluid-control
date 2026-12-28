module
public import SingleControl.HigherTorusRecover

/-! The extended kinetic propagator has the periodic vorticity formula on all
divergence-free H¹ inputs, including the contribution from the constant mode. -/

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

theorem orbit (hy : Driven F S Y) (hw : Linearized Y 0 S W) (s t : I) :
    curlMap (realize 1 (W t)) =
      A.solution (curlMap (realize 1 (W s))) (drift A (physicalMean (W s))) (s,t) := by
  let c := physicalMean (W s)
  have hg : IntegrableOn (load A c) (Icc 0 S) := (continuous_load A c).integrableOn_Icc
  have hm := orbit_mild A hy hw s
  exact (congrFun (hm.unique (HigherEuler.mild A.flow.laws (perturbation A.path)
    (rotation W s) hg s)) t).trans
      (HigherEuler.run_continuous_input A.flow.laws (perturbation A.path) (rotation W s)
        (drift A c) hg (fun r => by rw [load,Kernel.clip_eq]) s t)

def formula (t s : I) (x : phase 1) : L2 :=
  physical (constantField (meanPlane 1 x.val)) +
    K (encode (A.solution (curlMap x.val) (drift A (meanPlane 1 x.val)) (s,t)))

theorem formula_continuous (t s : I) : Continuous (formula A t s) := by
  have hm : Continuous (fun x : phase 1 => meanPlane 1 x.val) :=
    (meanPlane_continuous 1).comp continuous_subtype_val
  have hc : Continuous (fun c => physical (constantField c)) := by
    simpa only [Function.comp_def, PhysicalMeanZeroDensity.constantRealization_apply,
      realization_realize] using (realization 1).continuous.comp (constantRealization 1).continuous
  have h₁ := (drift_continuous A).comp hm
  have h₂ : Continuous (fun x : phase 1 => curlMap x.val) :=
    curlMap.continuous.comp continuous_subtype_val
  have h₃ := (run_continuous A.flow.transport (perturbation A.path) s t).comp (h₂.prodMk h₁)
  exact (hc.comp hm).add (K.continuous.comp (encode.continuous.comp h₃))

theorem full_reconstruction (hy : Driven F S Y) (he : Agrees Y U) (t s : I) (x : phase 1) :
    view (U.op t s (down x)) = formula A t s x := by
  refine congrFun ((section_dense hy s).equalizer
    (view.continuous.comp ((U.op t s).continuous.comp down.continuous))
      (formula_continuous A t s) ?_) x
  funext W
  have hw : Linearized Y 0 S W.val := W.property
  change view (U.op t s (down (sectionAt Y s W))) = formula A t s (sectionAt Y s W)
  rw [down_section]
  change view (U.op t s (state (W.val s) (hw.sol s s.property))) =
    physical (constantField (meanPlane 1 (realize 1 (W.val s)))) +
      K (encode (A.solution (curlMap (realize 1 (W.val s)))
        (drift A (meanPlane 1 (realize 1 (W.val s)))) (s,t)))
  rw [he W.val hw,UniformPeriodic.view_state,meanPlane_realize,← orbit A hy hw s t,
    reconstruct _ (hw.sol t t.property),mean_equal hy hw t s]

end SingleControl.HigherTorus
