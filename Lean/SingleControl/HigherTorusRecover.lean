module
public import SingleControl.HigherTorusOrbit
public import SingleControl.UniformPeriodicStable

/-! Recovery of the whole physical velocity from its curl and constant mode. -/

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

theorem reconstruct (v : SmoothField) (hv : v ∈ solenoidalFields) :
    physical v = physical (constantField (physicalMean v)) + K (encode (curlMap (realize 1 v))) := by
  obtain ⟨h₁,h₂⟩ := centered v hv
  have hh := reconstructed _ h₁ h₂
  rw [map_sub,map_sub,curl_constant,sub_zero,toL2_representativeField,physical_sub] at hh
  exact sub_eq_iff_eq_add'.mp hh.symm

def down : phase 1 →L[ℝ] X :=
  ((forget 1).comp (phase 1).subtypeL).codRestrict (phase 0) (by
    intro x
    have hi : Set.MapsTo (forget 1) (smoothStates 1) (smoothStates 0) := by
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨v,hv,(forget_realize 1 v).symm⟩
    exact hi.closure (forget 1).continuous x.property)

def sectionAt (Y : ℝ → SmoothField) (t : I) : trajectories Y S →ₗ[ℝ] phase 1 where
  toFun W := ⟨realize 1 (W.val t),(smoothStates 1).le_topologicalClosure
    ⟨W.val t,(show Linearized Y 0 S W.val from W.property).sol t t.property,rfl⟩⟩
  map_add' _ _ := Subtype.ext ((realize 1).map_add _ _)
  map_smul' c _ := Subtype.ext ((realize 1).map_smul c _)

theorem section_dense (hy : Driven F S Y) (t : I) : DenseRange (sectionAt Y t) := by
  have hd := (denseRange_inclusion_iff (smoothStates 1).le_topologicalClosure).mpr
    fun _ h => h
  apply hd.mono
  rintro _ ⟨⟨_,v,hv,rfl⟩,rfl⟩
  obtain ⟨W,hw,he⟩ := Phases.Periodic.through hy t.property hv
  exact ⟨⟨W,hw⟩,Subtype.ext (congrArg (realize 1) he)⟩

theorem down_section (W : trajectories Y S) (t : I) :
    down (sectionAt Y t W) = read Y t W := Subtype.ext (forget_realize 1 (W.val t))

theorem drift_continuous : Continuous (drift A) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply (ContinuousMap.toLp 2 haar ℝ).continuous.comp
  change Continuous (fun p : Plane × I => driftField A p.1 p.2)
  unfold driftField
  simp only [ContinuousMap.neg_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply]
  fun_prop

theorem run_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : Kernel S E) (N : Perturbation S E) (s t : I) :
    Continuous (fun p : E × C(I,E) => T.run N p.1 p.2 (s,t)) := by
  let V := T.evolution N
  let G := fun g : C(I,E) => g.comp (⟨Prod.snd,continuous_snd⟩ : C(I × I,I))
  have hg : Continuous G := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.eval continuous_snd.snd
  simp_rw [Kernel.duhamel]
  refine ((V.op t s).continuous.comp continuous_fst).add ?_
  have hj : Continuous (fun p : E × C(I,E) => V.step (G p.2)) :=
    V.step.continuous.comp (hg.comp continuous_snd)
  exact hj.eval (continuous_const (y := (s,t)))

end SingleControl.HigherTorus
