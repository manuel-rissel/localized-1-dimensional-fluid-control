module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReturnGraph

/-! # The periodic return rule with physical velocities

The reference is tested on precisely the endpoints and constant
force in Definition 4.1. Insertion times and the actual propagator
are now explicit. Existence of the operators follows from the driven
path, including in the reverse implication.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Return

open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField ofSmooth realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff representativeField
  lift_representativeField)
open LinearizedVorticityOperator (mixed realize_mixed)
open GlobalVectorCalculus (planarCurl)
open Planar.TorusCriterion (Driven)
open Planar.FourierControl (Linearized propagates smoothPairs)
open Planar.Extras.TorusCurl (K)
open scoped ContDiff Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 900000

variable {S : ℝ} {F : SmoothField} {Y W : ℝ → SmoothField}
local notation "I" => Time S

open Planar.FourierControl (Motion Returns)
open Planar.TorusCriterion
open Families ForcedSpace ForcedEvolution
local notation "E" => Planar.FourierControl.H1

theorem velocity_unique (hy : Driven F S Y) (A B : Operators S (background Y))
    (s b : I) (hs : s ≤ b) :
    A.velocity.op b s = B.velocity.op b s := by
  apply ContinuousLinearMap.ext
  intro u
  exact (graph_iff B hy s b hs u _).mp ((graph_iff A hy s b hs u _).mpr rfl)

/-- Invariance of the subspace in physical coordinates under the
propagators of all admissible reference paths. -/
def PhysicalReturns (L : Submodule ℝ E) : Prop :=
  ∀ S : ℝ, ∀ hS : 0 < S, ∀ (D : SmoothField) (Y : ℝ → SmoothField),
    D ∈ solenoidalFields → physicalMean D = 0 →
    Motion 0 S Y (fun _ => D) → (∀ t ∈ Icc (0:ℝ) S, physicalMean (Y t) = 0) →
    realize 1 (Y 0) ∈ L → realize 1 (Y S) ∈ L → realize 1 D ∈ L →
    ∀ (A : Operators S (background Y)) (s : Time S) (u : H1.State),
      (coordinates.symm u).val ∈ L →
      (coordinates.symm (A.velocity.op (⟨S,right_mem_Icc.mpr hS.le⟩ : Time S) s u)).val ∈ L

theorem returns_iff (L : Submodule ℝ E) : Returns L ↔ PhysicalReturns L := by
  constructor
  · intro h T hT D Z hd hm hz hμ h₀ h₁ hf A s u hu
    let b : Time T := ⟨T,right_mem_Icc.mpr hT.le⟩
    have hs : s ≤ b := s.property.2
    have hp := (graph_iff A (driven hd hz) s b hs u (A.velocity.op b s u)).mpr rfl
    exact h T hT D Z hd hm hz hμ h₀ h₁ hf s s.property _ _ hp hu
  · intro h T hT D Z hd hm hz hμ h₀ h₁ hf r hr x y hp hx
    let s : Time T := ⟨r,hr⟩
    let b : Time T := ⟨T,right_mem_Icc.mpr hT.le⟩
    have hs : s ≤ b := hr.2
    have hy := driven hd hz
    obtain ⟨A⟩ := moving_operators hT.le (path hy) (solenoidal hy)
    obtain ⟨u,rfl,rfl⟩ := (propagates_iff A hy s b hs x y).mp hp
    have hu : (coordinates.symm (coordinates u)).val ∈ L := by
      rw [coordinates.symm_apply_apply]
      exact hx
    exact h T hT D Z hd hm hz hμ h₀ h₁ hf A s (coordinates u) hu

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {ν : ℝ} {D : SmoothFreeEvolution.Data ν} {Q : ℝ → ℝ}
    {e : Evolution C(K,phase 1)}

/-- The periodic Euler return argument for the two-time physical velocity evolution. -/
theorem physical_periodic_euler_return (hν : 0 < ν) (H : Model e hν D Q) :
    PhysicalReturns (ambient e H.idle) :=
  (returns_iff _).mp (Planar.TorusCriterion.periodic_euler_return hν H)

end Planar.Linearised.Periodic.Return
