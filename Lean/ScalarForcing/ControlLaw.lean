module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PeriodicData

/-!
# Scalar forcing and prescribed terminal projections

This file uses only the definitions in ControlFoundations.PeriodicData and Mathlib.
In particular it has no import of the construction or control argument.
The single coefficient is a real scalar function on the real time axis.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set MeasureTheory Registry

/-- One velocity actuator works uniformly in viscosity, final time,
integer Sobolev order, data, observations and size of the final interval.
The control may be chosen after all these parameters are specified. -/
def ProjectionControllability (ω : Set Torus) : Prop :=
  ∃ W : C(Torus, Plane),
    IsSmooth W ∧ tsupport W ⊆ ω ∧ HasCompactSupport W ∧
    (∀ x, divergence (lift W) x = 0) ∧ (∫ q, W q ∂haar) = 0 ∧
    toL2 W ≠ 0 ∧
    ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
    ∀ f : ℝ → L2, PrescribedForce r T f →
    ∀ u₀ target : L2, Velocity u₀ → Velocity target → MemHs r target →
    mean target = mean u₀ + (∫ t in (0:ℝ)..T, mean (f t)) →
    ∀ ε : ℝ, 0 < ε →
    ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E →
    ∀ δ : ℝ, 0 < δ → δ < T →
    ∃ α : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧
      tsupport α ⊆ Ioo (T - δ) T ∧
      ∃ u : ℝ → L2, Solution ν T u₀ (fun t => f t + α t • toL2 W) u ∧
        Terminal r ε E (u T) target

end ControlFoundations.ScalarForcing
