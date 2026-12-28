module
public import SingleControl.HigherTorusBackground
public import SingleControl.HigherTorusScalar
public import Planar.Linearised.Torus.ReturnDynamics

/-! The constant Fourier mode acts as a prescribed scalar load. -/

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

theorem rep_value (u : SmoothField) (q : Torus) :
    representativeField u q = period • u.val (period⁻¹ • representative q) := by
  have hr : toTorus (representative q) = q := by
    funext i
    fin_cases i <;> exact Quotient.out_eq _
  have h := congrFun (lift_representativeField u) (representative q)
  rwa [lift,hr,PeriodGeometry.rescale_apply] at h

theorem rep_sub (u v : SmoothField) (q : Torus) :
    representativeField (u-v) q = representativeField u q - representativeField v q := by
  rw [rep_value,rep_value,rep_value,← smul_sub]
  rfl

theorem constant_curl (c : Plane) :
    planarCurl (lift (representativeField (constantField c))) = 0 := by
  have he : lift (representativeField (constantField c)) = fun _ => period • c :=
    by funext x; exact rep_value (constantField c) (toTorus x)
  rw [he]
  funext x
  simp [planarCurl,PhysicalStress.directional]

theorem curl_constant (c : Plane) : curlMap (realize 1 (constantField c)) = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [curlMap_ae (constantField c)] with q hq
  rw [hq,constant_curl]
  rfl

def driftField (c : Plane) : C(I,C(Torus,ℝ)) :=
  -((period • c).1 • coefficient A.path 0 + (period • c).2 • coefficient A.path 1)

def drift (c : Plane) : C(I,Scalar) :=
  ⟨fun t => (driftField A c t).toLp 2 haar ℝ,
    (ContinuousMap.toLp 2 haar ℝ).continuous.comp (driftField A c).continuous⟩

theorem drift_ae (c : Plane) (t : I) :
    ∀ᵐ q ∂haar, drift A c t q =
      -fderiv ℝ (planarCurl (lift (representativeField (Y t)))) (representative q) (period • c) := by
  filter_upwards [ContinuousMap.coeFn_toLp (driftField A c t) (p := 2) (μ := haar) (𝕜 := ℝ)]
    with q hq
  change (driftField A c t).toLp 2 haar ℝ q = _
  rw [hq,PhysicalStress.clm_apply_coordinates]
  rfl

theorem centered (v : SmoothField) (hv : v ∈ solenoidalFields) :
    v - constantField (physicalMean v) ∈ solenoidalFields ∧
      physicalMean (v - constantField (physicalMean v) : SmoothField) = 0 := by
  refine ⟨solenoidalFields.sub_mem hv (constantField_divergence _),?_⟩
  change physicalMean (fun p => v.val p - (constantField (physicalMean v)).val p) = 0
  rw [PhysicalMean.physicalMean_sub _ _ (smooth _).continuous (smooth _).continuous,
    AutonomousVelocity.physicalMean_constant,sub_self]

end SingleControl.HigherTorus
