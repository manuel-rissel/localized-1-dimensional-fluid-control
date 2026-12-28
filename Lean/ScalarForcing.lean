module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.ControlLaw
public import ScalarForcing.Main
public import ScalarForcing.Minimal
public import ScalarForcing.MeanObstruction
public import ScalarForcing.Unrestricted

/-!
# Terminal projections under a single localised force

All results in this module are unconditional apart from the open,
nonempty control region. See ScalarForcing.ControlLaw for the physical
conclusion and ScalarForcing.Main for the proof of short-time recovery.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing
open Set MeasureTheory Registry

variable {ω : Set Torus}

/-- Control of terminal projections in the energy formulation. -/
theorem projection_control (hω : IsOpen ω) (hne : ω.Nonempty) : ProjectionControllability ω := by
  obtain ⟨W,⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩,hc⟩ := one_profile hω hne
  exact ⟨W,h₁,h₂,h₃,h₄,h₅,h₆,hc⟩

/-- Explicit profile on the physical chart, and zero off the chart. -/
theorem formula (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ W : C(Torus,Plane), IsProfile ω W ∧ Controls W ∧
      ∃ z : Plane, ∃ a : ℝ, 0 < a ∧ 10*a < period ∧
        (∀ x : Plane, ‖x‖ ≤ 3*a → toTorus (z+x) ∈ ω) ∧
        (∀ x : Plane, ‖x‖ ≤ 3*a → lift W (z+x) =
          ActuatorFormula.A a x + ActuatorFormula.F a x) ∧
        ∀ q, (∀ x : Plane, ‖x‖ ≤ 3*a → toTorus (z+x) ≠ q) → W q = 0 := by
  obtain ⟨W,hW,hc⟩ := one_profile hω hne
  refine ⟨W,hW,hc,?_⟩
  obtain ⟨g,⟨z,a,ha,hs,hl,hchart,hout⟩,rfl⟩ := hW.2.2.2.2.2.2
  refine ⟨z,a,ha,hs,hl,?_,?_⟩
  · intro x hx
    exact congrArg₂ (· + ·) (hchart x hx 0) (hchart x hx 1)
  · intro q hq
    rw [ContinuousMap.add_apply,hout q hq,hout q hq,add_zero]

/-- Uniqueness, delayed regularity, and the full momentum law with pressure. -/
theorem regular (hω : IsOpen ω) (hne : ω.Nonempty) : RegularStatement ω :=
  regular_of_statement (one_profile hω hne)

/-- Among finite families for the mean-compatible problem, one is least. -/
theorem optimal (hω : IsOpen ω) (hne : ω.Nonempty) :
    IsLeast {n : ℕ | CanControlWith ω n} 1 :=
  minimal (one_profile hω hne)

/-- The three-input corollary for arbitrary endpoint means. -/
theorem arbitrary_mean (hω : IsOpen ω) (hne : ω.Nonempty) : UnrestrictedStatement ω :=
  unrestricted_of_statement hω hne (one_profile hω hne)

open ActuatorFormula (A M H c d)

/-- For every nonempty open region, one solenoidal profile A + M + H
gives Sobolev approximation and simultaneous exact finite-dimensional
observations by a single smooth scalar control in any terminal window.
The velocity is the unique energy solution on [0,T] and satisfies the
full momentum equation with spatially normalized pressure. The chart uses
the max norm on ℝ × ℝ. The vortex cutoffs use Euclidean distance. -/
theorem explicit_with_pressure {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ W : C(Torus, Plane),
      IsSmooth W ∧ tsupport W ⊆ ω ∧ HasCompactSupport W ∧
      (∀ x, divergence (lift W) x = 0) ∧ (∫ q, W q ∂haar) = 0 ∧ toL2 W ≠ 0 ∧
      (∃ z : Plane, ∃ a : ℝ, 0 < a ∧ 10*a < period ∧
        (∀ x : Plane, ‖x‖ ≤ 3*a → toTorus (z+x) ∈ ω) ∧
        (∀ x : Plane, ‖x‖ ≤ 3*a → lift W (z+x) =
          A a x + (M a (c a) x + H a (d a) x)) ∧
        ∀ q, (∀ x : Plane, ‖x‖ ≤ 3*a → toTorus (z+x) ≠ q) → W q = 0) ∧
      ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
      ∀ f : ℝ → L2, PrescribedForce r T f →
      ∀ u₀ target : L2, Velocity u₀ → Velocity target → MemHs r target →
      mean target = mean u₀ + (∫ t in (0:ℝ)..T, mean (f t)) →
      ∀ ε : ℝ, 0 < ε → ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E →
      ∀ δ : ℝ, 0 < δ → δ < T →
      ∃ α : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧
        tsupport α ⊆ Ioo (T-δ) T ∧
        ∃ u : ℝ → L2, FullSolution ν T r u₀ (fun t => f t + α t • toL2 W) u ∧
          Terminal r ε E (u T) target := by
  obtain ⟨W,hW,hctrl,hchart⟩ := formula hω hne
  obtain ⟨hsmooth,hsupp,hcompact,hdiv,hmean,hneW,_⟩ := hW
  refine ⟨W,hsmooth,hsupp,hcompact,hdiv,hmean,hneW,hchart,?_⟩
  intro ν T hν hT r f hf u₀ target hx hy hr hm ε hε E hE δ hd hlt
  obtain ⟨α,hα,hk,hs,u,hu,ht⟩ :=
    hctrl ν T hν hT r f hf u₀ target hx hy hr hm ε hε E hE δ hd hlt
  have hf' := EnergyComparison.prescribed_add_profile hf hsmooth hα.continuous
  exact ⟨α,hα,hk,hs,u,full_solution hν hT hf' hu,ht⟩

end ControlFoundations.ScalarForcing
