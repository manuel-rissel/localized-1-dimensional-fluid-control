module
public import SingleControl.HigherTorusFull

/-! Scalar and kinetic evolution for the same moving background. -/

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
local notation "H₀" => Sobolev ((0 : ℕ) : ℝ)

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
open PhysicalObservations (strong)
open PhysicalEnergy (unitCell)
open Energy (gradientOperator)

theorem physical_background (B : Family) (hS : 0 ≤ S)
    (h : ∀ t ∈ Icc 0 S, field B t ∈ solenoidalFields) :
    Nonempty (Operators S (background (field B))) := by
  apply moving_operators hS
  · unfold SmoothPath background
    simp only [lift_representativeField,PeriodGeometry.rescale_apply]
    exact ((contDiff_const (c := period)).fun_smul
      (B.smooth.comp (contDiff_fst.prodMk
        ((contDiff_const (c := period⁻¹)).fun_smul contDiff_snd)))).contDiffOn
  · intro t ht x
    rw [background,lift_representativeField]
    change PhysicalStress.divergence (PeriodGeometry.rescale period_pos (field B t)) x = 0
    rw [PeriodDifferential.divergence_rescale]
    exact h t ht _

structure EnergyLaw (Y : ℝ → SmoothField) (U : Kernel S X) (M : ℝ → ℝ) : Prop where
  continuous : Continuous M
  sharp : ∀ t ∈ Icc 0 S, IsLeast {a : ℝ | 0 ≤ a ∧
    ∀ x ∈ unitCell, ‖gradientOperator (Y t) x‖ ≤ a} (M t)
  laws : U.Transport
  agrees : Agrees Y U
  estimate : ∀ t s x, ‖U.op t s x‖ ≤ factor M t s * ‖x‖
  mean : ∀ t s x, meanPlane 0 (U.op t s x).val = meanPlane 0 x.val
  graph : ∀ s t : I, s ≤ t → ∀ x : X, x.val ∈ (strong 0).topologicalClosure →
    ∀ y : H₀, (x.val,y) ∈ Graph 0 Y s t ↔ y = (U.op t s x).val

theorem energy (hy : Driven F S Y) (hS : 0 ≤ S) :
    ∃ (U : Kernel S X) (M : ℝ → ℝ), EnergyLaw Y U M := by
  obtain ⟨M,hc,hn,hm,he⟩ := supremum hy hS
  obtain ⟨U,h₁,h₂,h₃⟩ := extension hy hS hc hn hm
  exact ⟨U,M,hc,he,h₁,h₂,h₃,conserved hy h₂,graph_iff hy h₂⟩

theorem linearized_euler (B : Family) (hS : 0 < S)
    (h : ∀ t ∈ Icc 0 S, field B t ∈ solenoidalFields) :
    ∃ (A : Operators S (background (field B))) (U : Kernel S X) (M : ℝ → ℝ),
      (∀ m : ℕ, Forced A m) ∧ EnergyLaw (field B) U M ∧
      (∀ t s : I, ∀ x : phase 1, view (U.op t s (down x)) = formula A t s x) ∧
      (∀ (w : Scalar) (s t : I), (∫ q, A.solution w 0 (s,t) q ∂haar) = ∫ q, w q ∂haar) ∧
      (∀ (c : ℝ) (s t : I), A.solution (Lp.const 2 haar c) 0 (s,t) = Lp.const 2 haar c) := by
  obtain ⟨A⟩ := physical_background B hS.le h
  have hy := driven_background B hS h
  obtain ⟨U,M,he⟩ := energy hy hS.le
  exact ⟨A,U,M,forced_of_operators A,he,full_reconstruction A hy he.agrees,
    A.conservation,A.fixed⟩

end SingleControl.HigherTorus
