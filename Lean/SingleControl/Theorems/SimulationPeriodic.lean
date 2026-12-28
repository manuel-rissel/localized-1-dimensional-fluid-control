module
public import SingleControl.Theorems.SimulationPeriodicPieces

/-! # Smooth controls simulating a piecewise smooth periodic auxiliary force -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Simulation.Periodic
open Set MeasureTheory Auxiliary Auxiliary.Torus
open FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields projection_realize)
open PhysicalControlReachability (rhs)
open PhysicalObservations (physical physical_add physical_sub realization realization_realize)
open PhysicalEnergy (unitCell)
open TorusSobolev (projection)
open UniformPeriodic (X read read_val read_state view view_state dist_view idle idle_end Parameters)
open UniformReturn (space Window)
open Planar.Interior.SmoothReturn (Through)
open ForceProjection (project)
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local instance : CompactSpace unitCell := isCompact_iff_compactSpace.mp isCompact_Icc

variable {u D : ℝ → SmoothField} {s t v ν T l L R W M δ : ℝ}

open UniformPeriodic (clock)
open Increments (Response Controls)
variable {a b : ℝ} {N : Finset ℝ} {ι J : Type} [Fintype ι] [TopologicalSpace J]
  {Z : ℝ → C(J,X)} {y : ℝ → X} {m r : ℝ → ℝ}
  {hl : 0 < l} {hle : l ≤ L} {hT : 0 < T} {G : ι → SmoothField}
  {P : UniformReturn.Clock X (Parameters l L R T) T}
  {q : Parameters l L R T} {f : Response J X (Parameters l L R T)}

open PhysicalObservations (representativeField)
open Planar.FiniteControls (total)
variable [CompactSpace J] {B : Set L2} {ε : ℝ}

theorem permitted_smooth (hd : Joint D) (N : Finset ℝ)
    (hs : ∀ v ∈ Icc a b, D v ∈ solenoidalFields)
    (ha : ∀ v ∈ Icc a b, read (D v) ∈ space P) :
    ∃ M : ℝ, 0 ≤ M ∧ Permitted P N D M a b := by
  obtain ⟨M,hM,h⟩ := Auxiliary.uniform hd (K := unitCell) isCompact_Icc a b 2
  refine ⟨M,zero_le_one.trans hM,?_⟩
  intro s t hs' _ ht _
  have hi := Icc_subset_Icc hs' ht
  exact ⟨D,hd,fun _ _ => rfl,fun v hv => hs v (hi hv),fun v hv => ha v (hi hv),
    fun x hx v hv => h x hx v (hi hv)⟩

/-- At each old jump both velocities receive the prescribed increment.
A single smooth control works for the entire data set and every comparison
meeting the spatial bounds. Both errors and norms are in physical units. -/
theorem simulate (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T)
    (hG : ∀ i, G i ∈ solenoidalFields)
    (hd : Permitted (clock hl hle hT R (fun i => read (G i))) N D M a b)
    (hw : Window T a b) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hB : IsCompact B) (hv : ∀ x ∈ B, Velocity x)
    (Z₀ : C(J,X)) (Z : ℝ → C(J,X))
    (hz₀ : ∀ j, Z₀ j ∈ space (clock hl hle hT R (fun i => read (G i))))
    (hz : ∀ v ∈ N, ∀ j, Z v j ∈ space (clock hl hle hT R (fun i => read (G i))))
    (he : 0 < ε) :
    ∃ α : J → ι → ℝ → ℝ, Controls a b α ∧ ∀ j, ∀ q : Parameters l L R T,
      ∀ x, view x ∈ B → ∃ U, Solution q.ν (b-a) (view x)
        (fun t => total q.F (fun i => representativeField (G i)) (α j) (a+t)) U ∧
        ∀ y m r, Comparison N D Z j q W a b y m r →
          ordinaryL2Norm (U (b-a) - view (y b)) <
            ε + Real.exp ((∫ v in a..b, m v) + ε) *
              (ordinaryL2Norm (view (x + Z₀ j) - view (y a)) + ((∫ v in a..b, r v) + ε)) := by
  obtain ⟨δ,hδ,hr,hg⟩ := fine_enough physicalFactor (L/period^2) W M a b he
  obtain ⟨f,hf⟩ := exists_mesh (clock hl hle hT R (fun i => read (G i))) N
    (fun v => read (D v)) Z hw hδ
  obtain ⟨α,hα,h⟩ := Increments.torus_schedule hl hle hT hG hB hv Z₀ hz₀
    (hd.schedule hf hz) he
  refine ⟨α,hα,fun j q x hx => ?_⟩
  obtain ⟨U,hU,hclose⟩ := h j q x hx
  refine ⟨U,hU,fun y m r hy => ?_⟩
  have hbound := finish (estimate hd hf hM hW hy (x + Z₀ j))
    (mul_nonneg (sq_nonneg _) dist_nonneg) hg hr
  rw [← distance,← distance] at hbound
  have tri (x y z : L2) : ordinaryL2Norm (x-z) ≤ ordinaryL2Norm (x-y) + ordinaryL2Norm (y-z) := by
    simp only [ordinaryL2Norm,← dist_eq_norm,← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) period_pos.le
  exact (tri _ _ _).trans_lt (add_lt_add_of_lt_of_le hclose hbound)

end SingleControl.Theorems.Simulation.Periodic
