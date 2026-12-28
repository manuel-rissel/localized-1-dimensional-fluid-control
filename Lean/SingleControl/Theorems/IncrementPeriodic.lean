module
public import SingleControl.Theorems.IncrementSignals
public import SingleControl.UniformPeriodic

/-! # Compiling runs to physical coefficients on the torus -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Increments
open Set SingleControl.UniformReturn

open Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (realization representativeField)
open PhysicalPhaseSpace (solenoidalFields)
open RealSmoothSobolev (SmoothField)
open TorusSobolev (Sobolev)
open SingleControl.UniformPeriodic
open Planar.FiniteControls (total)
open Planar.TorusCriterion (spanFamily)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {l L R T ε : ℝ} {ι J : Type} [Fintype ι] [TopologicalSpace J]
  {m : ℕ} {k : Energy.Forcing} {G : ι → SmoothField}

theorem torus_solutions (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (R : ℝ) (W : ι → X) :
    Implements (clock hl hle hT R W) (fun a b u q x y =>
      End q.ν a b (drive q.F W u) x y) := by
  refine ⟨fun hf => hf,?_⟩
  intro a b c u v q x y z hab hbc hu hv hx hy
  apply End.merge (y := y) _ _ hab.2.1 hbc.2.1
  · apply hx.congr
    intro t ht
    have he (i) : (u+v) i t = u i t := hv.left (u := fun _ => u) 0 i ht.2
    simp only [drive,he]
  · apply hy.congr
    intro t ht
    have he (i) : (u+v) i t = v i t := hu.right (v := fun _ => v) 0 i ht.1
    simp only [drive,he]

theorem lift_family (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (R : ℝ)
    (hG : ∀ i, G i ∈ solenoidalFields) (Z : C(J,L2))
    (hz : ∀ j, ∃ v ∈ Energy.Torus.space m k (spanFamily G), realization m v = Z j) :
    ∃ z : C(J,X), (∀ j, view (z j) = Z j) ∧
      ∀ j, z j ∈ space (clock hl hle hT R (fun i => read (G i))) := by
  choose v hv he using hz
  choose f hf ha using fun j => generated hl hle hT R hG (hv j)
  have h (j : J) : view (f j) = Z j := (hf j).trans (he j)
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro j
    apply convergence
    simp only [h]
    exact Z.continuous.continuousAt
  exact ⟨⟨f,hc⟩,h,fun j => mem_space.mpr (ha j)⟩

end SingleControl.Theorems.Increments
