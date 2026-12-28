module
public import SingleControl.HigherTorusPhysical
public import SingleControl.HigherTorusOrder

/-! Linearized Euler on the torus. Rough source estimate, conservation,
two-time energy extension, velocity recovery and variation of constants all
hold for the same prescribed smooth path. -/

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
open PhysicalForcedReference (field)

structure Evolution (A : Operators S (background Y)) (U : Kernel S X) (M : ℝ → ℝ) : Prop where
  scalar : ∀ m : ℕ, Forced A m
  integral : ∀ (w : Scalar) (s t : I), (∫ q, A.solution w 0 (s,t) q ∂haar) = ∫ q, w q ∂haar
  constant : ∀ (c : ℝ) (s t : I), A.solution (Lp.const 2 haar c) 0 (s,t) = Lp.const 2 haar c
  kinetic : EnergyLaw Y U M
  unique : ∀ V : Kernel S X, Agrees Y V → ∀ s t, U.op t s = V.op t s
  bound : ∀ t s x, ‖view (U.op t s x)‖ ≤ factor M t s * ‖view x‖
  recovery : ∀ t s : I, ∀ x : phase 1, view (U.op t s (down x)) = formula A t s x
  regular : ∀ (m : ℕ) (c : Plane), ContinuousHs m (drift A c)
  average : ∀ (t : I) (c : Plane), (∫ q, drift A c t q ∂haar) = 0
  source : ∀ (c : Plane) (t : I), ∀ᵐ q ∂haar, drift A c t q =
    -fderiv ℝ (planarCurl (lift (representativeField (Y t)))) (representative q) (period • c)
  variation : ∀ {G Z : ℝ → SmoothField} (h : Inhomogeneous Y G S Z) (s t : I),
    physical (Z t) = view (U.op t s (path h.sol s)) +
      ∫ r in (s:ℝ)..(t:ℝ), view (U.op t (U.clip r) (path h.force (U.clip r)))

theorem periodic_evolution (B : Family) (hS : 0 < S)
    (h : ∀ t ∈ Icc 0 S, field B t ∈ solenoidalFields) :
    ∃ (A : Operators S (background (field B))) (U : Kernel S X) (M : ℝ → ℝ), Evolution A U M := by
  obtain ⟨A,U,M,hf,he,hr,hi,hc⟩ := linearized_euler B hS h
  have hy := driven_background B hS h
  refine ⟨A,U,M,hf,hi,hc,he,fun V hv => unique_extension hy he.agrees hv,physical_estimate he,
    hr,drift_regular A,fun t => drift_zero_mean A t (h t t.property),drift_ae A,?_⟩
  exact fun {_ _} h => physical_duhamel hy he h

end SingleControl.HigherTorus
