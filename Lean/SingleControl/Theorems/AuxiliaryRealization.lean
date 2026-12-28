module

public import SingleControl.Theorems.AuxiliaryWall
public import SingleControl.Theorems.AuxiliaryTorusCosts
public import SingleControl.Theorems.IncrementWalls
public import SingleControl.Theorems.IncrementOrbit

/-! # Smooth controls for the exact integral mesh, in both geometries -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary
open Set UniformReturn Increments
variable {l L R T a b ε δ : ℝ} {N : Finset ℝ}
  {ι J : Type} [Fintype ι] [TopologicalSpace J] [CompactSpace J]

namespace Wall
open LocalizedBoundary LocalizedBoundary.Spatial Planar.Interior Passage WallEvolution
open UniformReturn.Bounded
variable {Ω Γ : Set Plane} {B : Set (Solenoidal Ω)} {D : ℝ → Plane → Plane}

/-- Smooth realization of any fixed fine mesh, allowing one additional
initial translation and arbitrary continuous parameters in the old jumps. -/
theorem realize_mesh (dom : Domain Ω Γ) (w : ι → X Ω) (hl : 0 < l)
    (hd : Smooth D) (ha : ∀ r ∈ Icc a b, field dom hd r ∈ translations dom w hl L R T)
    (hB : IsCompact B) (Z₀ : C(J,Solenoidal Ω)) (Z : ℝ → C(J,Solenoidal Ω))
    (hz₀ : ∀ j, Z₀ j ∈ translations dom w hl L R T)
    (hz : ∀ r ∈ N, ∀ j, Z r j ∈ translations dom w hl L R T)
    {g : Response J (Solenoidal Ω) (Parameters Ω l L R T)}
    (h : Mesh (clock dom w hl L R T) N δ (field dom hd) Z a b g) (he : 0 < ε) :
    ∃ u : J → ι → ℝ → ℝ, Controls a b u ∧ ∀ j, ∀ q : Parameters Ω l L R T,
      ∀ x ∈ B, ∃ y, End q.ν a b (Multiple.drive q.F w (u j)) x y ∧
        dist y (g j q (x + Z₀ j)) < ε :=
  bounded_schedule dom w hl hB Z₀ hz₀ (h.schedule (field_continuous dom hd) ha hz) he

end Wall

namespace Torus
open FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (representativeField)
open RealSmoothSobolev (SmoothField)
open PhysicalPhaseSpace (solenoidalFields)
open UniformPeriodic
open Planar.FiniteControls (total)
attribute [local irreducible] TorusSobolev.HasOrder
local instance : CompleteSpace X := ForcedEvolution.phase_complete 0
variable {D : ℝ → SmoothField} {G : ι → SmoothField} {B : Set L2}

theorem realize_mesh (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T)
    (hG : ∀ i, G i ∈ solenoidalFields)
    (hd : Joint D)
    (ha : ∀ r ∈ Icc a b, read (D r) ∈ space (clock hl hle hT R (fun i => read (G i))))
    (hB : IsCompact B) (hv : ∀ x ∈ B, Velocity x)
    (Z₀ : C(J,X)) (Z : ℝ → C(J,X))
    (hz₀ : ∀ j, Z₀ j ∈ space (clock hl hle hT R (fun i => read (G i))))
    (hz : ∀ r ∈ N, ∀ j, Z r j ∈ space (clock hl hle hT R (fun i => read (G i))))
    {g : Response J X (Parameters l L R T)}
    (h : Mesh (clock hl hle hT R (fun i => read (G i))) N δ
      (fun r => read (D r)) Z a b g) (he : 0 < ε) :
    ∃ u : J → ι → ℝ → ℝ, Controls a b u ∧ ∀ j, ∀ q : Parameters l L R T,
      ∀ x, view x ∈ B → ∃ U, Solution q.ν (b-a) (view x)
        (fun t => total q.F (fun i => representativeField (G i)) (u j) (a+t)) U ∧
        ordinaryL2Norm (U (b-a) - view (g j q (x + Z₀ j))) < ε :=
  torus_schedule hl hle hT hG hB hv Z₀ hz₀ (h.schedule (read_joint hd) ha hz) he

end Torus
end SingleControl.Theorems.Auxiliary
