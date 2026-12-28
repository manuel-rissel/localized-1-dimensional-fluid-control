module
public import SingleControl.Theorems.RankTransport
public import Planar.FixedMean.Control

/-! # From local return on the torus to the physical fluctuation test -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalTorus
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (strong mem_strong_iff representativeField)
open Planar Planar.FixedMean
open Planar.TorusCriterion (spanFamily)
open Planar.FourierControl (LocallySaturating generated)
open SingleControl.Energy.Torus (space constant_one)
attribute [local irreducible] TorusSobolev.HasOrder

variable {ι : Type} [Fintype ι] {g : ι → SmoothField}
  {ν T : ℝ} {f : ℝ → L2}

omit [Fintype ι] in
/-- The generated space exhausts the whole zero-mean phase by the
compact-support, passive transport and exceptional-disk argument. -/
theorem exhaustion (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) (hs : LocallySaturating (spanFamily g)) :
    (strong 1).topologicalClosure ≤ generated (spanFamily g) := by
  have hH : spanFamily g ≤ (strong 1).comap (realize 1) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (mem_strong_iff 1 _).mpr ⟨g i,hg i,hz i,rfl⟩
  have hl : Energy.Torus.Local 1 (space 1 .constant (spanFamily g)) := by
    rw [constant_one]
    exact hs
  obtain ⟨_,hc,hr⟩ := Energy.Torus.admissible_space 1 .constant (spanFamily g)
  rw [← constant_one]
  exact (RankTransport.torus_by_support le_rfl hc hr (Energy.Torus.mean_zero hH) hl).2.2.2.2.2

/-- All zero-mean physical directions are realized for the given force
and initial state, with a common family of controls on each test space. -/
theorem physical_availability (A : Data (fun i => representativeField (g i)) ν T f)
    (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0)
    (hs : LocallySaturating (spanFamily g)) (x : L2) (z : Linearised.Periodic.H1.State)
    (P : Type) [MetricSpace P] [CompactSpace P] (a : C(P,ℝ)) :
    PhysicalTest (fun i => representativeField (g i)) ν T x f (a • ContinuousMap.const P z) := by
  apply (A.available_physical_iff x z).mp _ P a
  apply A.space_available x
  exact A.generated_le x hg hz (exhaustion hg hz hs
    ((mem_zeroPhase_iff _).mp (coordinates.symm z).property))

end SingleControl.Theorems.PrimalTorus
