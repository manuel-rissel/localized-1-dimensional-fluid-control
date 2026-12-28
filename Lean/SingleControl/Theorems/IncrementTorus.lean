module
public import SingleControl.Theorems.IncrementSignals
public import SingleControl.Theorems.IncrementPeriodic

/-! # Compact increments in the ordinary physical energy norm -/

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
variable {l L R T ε : ℝ} {ι J : Type} [Fintype ι] [TopologicalSpace J] [CompactSpace J]
  {m : ℕ} {k : Energy.Forcing} {G : ι → SmoothField}

/-- On every sufficiently short interval the common family of controls
works for all physical velocities and admissible viscosity and force data.
Only continuity of the increments in energy is needed. -/
theorem torus (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (R : ℝ)
    (hG : ∀ i, G i ∈ solenoidalFields)
    (Z : C(J,L2))
    (hz : ∀ j, ∃ v ∈ Energy.Torus.space m k (spanFamily G), realization m v = Z j)
    {D : Set L2} (hd : IsCompact D) (hv : ∀ x ∈ D, Velocity x) (he : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' < ε ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ a b, Window T a b → b-a < δ →
      ∃ u : J → ι → ℝ → ℝ, Controls a b u ∧
      ∀ j, ∀ ν ∈ Icc l L, ∀ F : ℝ → L2, Input T F → period^2 * cost T F ≤ R^2 →
        ∀ x ∈ D, ∃ U, Solution ν (b-a) x
          (fun t => total F (fun i => representativeField (G i)) (u j) (a+t)) U ∧
          ordinaryL2Norm (U (b-a) - (x + Z j)) < ε' := by
  obtain ⟨K,hK,hmem⟩ := compact_view hd hv
  obtain ⟨z,hz',ha⟩ := lift_family hl hle hT R hG Z hz
  obtain ⟨δ,hδ,h⟩ := translation _ hK z ha (div_pos (half_pos he) (sq_pos_of_pos period_pos))
  refine ⟨ε/2,half_pos he,half_lt_self he,δ,hδ,fun a b hab ht => ?_⟩
  obtain ⟨f,hf,hf'⟩ := h a b hab ht
  obtain ⟨u,hu,heq⟩ := hf.signals (torus_solutions hl hle hT R (fun i => read (G i)))
  refine ⟨u,hu,?_⟩
  intro j ν hν F hF hc x hx
  let q : Parameters l L R T := ⟨ν,hν,F,hF,hc⟩
  obtain ⟨w,hw,rfl⟩ := hmem x hx
  obtain ⟨U,hU,eU⟩ := heq j q w
  rw [physical_drive hG] at hU
  refine ⟨U,hU,?_⟩
  rw [eU,← hz' j]
  have hb : dist (f j q w) (w + (1:ℝ) • z j) < ε/2 / period^2 := by
    simpa only [one_smul] using hf' j q w hw
  simpa only [one_smul] using physical_error 1 w (f j q w) (z j) hb

end SingleControl.Theorems.Increments
