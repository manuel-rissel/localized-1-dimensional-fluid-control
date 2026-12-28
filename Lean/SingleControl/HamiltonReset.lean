module
public import SingleControl.Hamiltonian
public import SingleControl.ResetEvolutionTimed

/-! # Reset using actual Hamiltonian rearrangements -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {ν a b ε : ℝ} {D : Set (Data Ω b)}

theorem hamiltonian_reset (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    (hc : IsCompact D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ η ∈ Ioo 0 ((b-a)/(n:ℝ)), ∃ J : ℕ → Update Ω,
      (∀ k < n, if k = 0 then J k = recover dom else
        J k ∈ motions dom (Hamilton.motions Ω)) ∧
      ∀ p ∈ D, (∃ q, Timed ν a ((b-a)/n) η J p n q) ∧
        ∀ q, Timed ν a ((b-a)/n) η J p n q → ‖q‖ < ε :=
  timed_motion_reset dom hν ha hab (M := Hamilton.motions Ω) Hamilton.Allowed.identity
    Hamilton.closed_under_composition (Lattice.tiling dom) hc hε

end SingleControl.Reset
