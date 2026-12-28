module
public import SingleControl.HigherTorusDrift

/-! Mixed curl formula for arbitrary incoming velocity mean. -/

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

theorem correction_ae (t : I) (v : SmoothField) (hv : v ∈ solenoidalFields) :
    ∀ᵐ q ∂haar, (perturbation A.path).op t (curlMap (realize 1 v)) q =
      fderiv ℝ (planarCurl (lift (representativeField (Y t)))) (representative q)
        (representativeField v q - period • physicalMean v) := by
  obtain ⟨h₁,h₂⟩ := centered v hv
  have he := correction_formula A t _ h₁ h₂
  rw [map_sub,map_sub,curl_constant,sub_zero] at he
  filter_upwards [he] with q hq
  rw [hq,rep_sub,rep_value (constantField _)]
  rfl

theorem advection_ae (t : I) (v : SmoothField) :
    ∀ᵐ q ∂haar, scalar 0 (A.advection 0 t (ofSmooth 1 (RealCurl.field v))) q =
      fderiv ℝ (planarCurl (lift (representativeField v))) (representative q)
        (representativeField (Y t) q) := by
  have hr : scalarLift (readScalar (ofSmooth 2 (RealCurl.field v))) =
      planarCurl (lift (representativeField v)) := by
    rw [readScalar_lift,lift_representativeField]
    funext p
    exact (physical_curl v p).symm
  have ha := A.advection_ae 0 t (RealCurl.field v)
  rw [hr] at ha
  exact ha

theorem mixed_curl (t : I) (hy : Y t ∈ solenoidalFields) (v : SmoothField)
    (hv : v ∈ solenoidalFields) :
    curlMap (realize 1 (mixed (Y t) v)) =
      scalar 0 (A.advection 0 t (ofSmooth 1 (RealCurl.field v))) +
      (perturbation A.path).op t (curlMap (realize 1 v)) - drift A (physicalMean v) t := by
  let a := scalar 0 (A.advection 0 t (ofSmooth 1 (RealCurl.field v)))
  let b := (perturbation A.path).op t (curlMap (realize 1 v))
  apply Lp.ext
  filter_upwards [curlMap_mixed _ _ hy hv,advection_ae A t v,correction_ae A t v hv,
    drift_ae A (physicalMean v) t,Lp.coeFn_add a b,Lp.coeFn_sub (a+b) (drift A (physicalMean v) t)]
    with q he hq hp hd hu hj
  rw [he,hj,Pi.sub_apply,hu,Pi.add_apply]
  unfold a b
  rw [hq,hp,hd,map_sub]
  abel

end SingleControl.HigherTorus
