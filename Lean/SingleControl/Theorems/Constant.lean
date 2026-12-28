module
public import SingleControl.Theorems.ConstantLower
public import SingleControl.Theorems.ConstantCount

/-! # Section 6 for arbitrary closed, stationary-invariant spaces

The bounded-domain results are `Stationary.bounded` and
`Stationary.Mix.moments`, `lower_one`, and `lower_zero`.
The periodic case below includes the full phase-space equality.
In both geometries forward propagation along constant trajectories
already gives the mixed-interaction clause by differentiation.
-/

@[expose] public noncomputable section
namespace SingleControl.Stationary
open Set FlowAnalysis ControlFoundations
open PhysicalObservations (strong)
open TorusSobolev (Sobolev)
open SingleControl.Counting
attribute [local irreducible] TorusSobolev.HasOrder

/-- For a closed subspace of the mean-free phase, the stationary
interaction rule and one saturated disk imply global saturation. -/
theorem torus {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}
    (hm : m ≤ 1) (hA : A ≤ (strong m).topologicalClosure)
    (hc : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Periodic.Mix m A)
    (hl : Energy.Torus.Local m A) :
    let M := periodicVorticities hm A
    let r := Module.finrank ℝ (periodicL2 ⧸ M)
    Module.Finite ℝ (periodicL2 ⧸ M) ∧ r ≤ 4 ∧
      (exceptionalTorus A).Finite ∧ (exceptionalTorus A).ncard ≤ 2*r ∧
      M = ⊤ ∧ A = (strong m).topologicalClosure := by
  obtain ⟨hf,hr⟩ := h.rank hm hA hc hl
  obtain ⟨he,hn⟩ := h.count hm hA hc
  have ht := periodic_top hm hc he
  exact ⟨hf,hr.trans (by decide),he,hn,ht,le_antisymm hA
    (Submodule.topologicalClosure_minimal _ (periodic_reconstruction hm ht) hc)⟩

end SingleControl.Stationary
