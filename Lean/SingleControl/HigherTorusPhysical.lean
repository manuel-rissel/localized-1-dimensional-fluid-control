module
public import SingleControl.HigherTorusDuhamel
public import SingleControl.HigherTorusMean

/-! Physical energy bound and forcing identity on the torus of period 2π. -/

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
open SingleControl.HigherEuler (frame frame_cont)
open UniformPeriodic (norm_view view_state)
variable {G : ℝ → SmoothField}

theorem physical_estimate (he : EnergyLaw Y U M) (t s : I) (x : X) :
    ‖view (U.op t s x)‖ ≤ factor M t s * ‖view x‖ := by
  rw [norm_view,norm_view,mul_left_comm (factor M t s)]
  exact mul_le_mul_of_nonneg_left (he.estimate t s x) period_pos.le

theorem physical_duhamel (hy : Driven F S Y) (he : EnergyLaw Y U M)
    (h : Inhomogeneous Y G S Z) (s t : I) :
    physical (Z t) = view (U.op t s (path h.sol s)) +
      ∫ r in (s:ℝ)..(t:ℝ), view (U.op t (U.clip r) (path h.force (U.clip r))) := by
  let := phase_complete 0
  have hd := congrArg view (duhamel hy he h s t)
  have hg : Continuous (path h.force) := path_continuous (hz := h.force) h.continuous
  rw [map_add,← view.intervalIntegral_comp_comm ((frame_cont U t hg).intervalIntegrable _ _),
    show view (path h.sol t) = physical (Z t) from view_state _] at hd
  exact hd

theorem unique_extension {V : Kernel S X} (hy : Driven F S Y) (hu : Agrees Y U)
    (hv : Agrees Y V) (s t : I) : U.op t s = V.op t s := by
  have h : (⇑(U.op t s)) = ⇑(V.op t s) := by
    apply (read_dense hy s).equalizer (U.op t s).continuous (V.op t s).continuous
    funext W
    exact (hu W.val W.property t s).trans (hv W.val W.property t s).symm
  exact DFunLike.ext' h

end SingleControl.HigherTorus
