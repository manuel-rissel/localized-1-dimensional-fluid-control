module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Uniform padding at the end of a trajectory

Joint continuity in time and state gives a radius in the maximum
product metric. This controls the terminal error uniformly in both
the small extra time and the perturbation of the initial state.
-/

namespace FlowAnalysis
namespace Padding

variable {V : Type*} [NormedAddCommGroup V]

/-- Joint continuity at `(0,x)` and continuity of the reference trajectory at T
provide one state-error tolerance valid for every sufficiently small reserve
and every padding time between zero and that reserve.

This epsilon-delta statement is stronger than choosing a single reserve: r and
eta work for all positive `ρ ≤ r`. -/
theorem uniform_padding_near_terminal
    (Φ : ℝ × V → V) (v : ℝ → V) (T : ℝ) (x : V)
    (hT : 0 < T) (hΦ : ContinuousAt Φ (0, x)) (hΦzero : Φ (0, x) = x)
    (hv : ContinuousAt v T) (hvterminal : v T = x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < T / 2 ∧
      ∃ η : ℝ, 0 < η ∧
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
          ∀ b : ℝ, 0 ≤ b → b ≤ ρ →
            ∀ y : V, ‖y - v (T - ρ)‖ < η → ‖Φ (b, y) - x‖ < ε := by
  obtain ⟨δ, hδ, hΦδ⟩ := Metric.continuousAt_iff.mp hΦ ε hε
  obtain ⟨σ, hσ, hvσ⟩ := Metric.continuousAt_iff.mp hv (δ / 2) (half_pos hδ)
  have hbound : 0 < min (T / 2) (min δ σ) :=
    lt_min (half_pos hT) (lt_min hδ hσ)
  obtain ⟨r, hr, hrbound⟩ := exists_between hbound
  have hrT : r < T / 2 := lt_of_lt_of_le hrbound (min_le_left _ _)
  have hrδ : r < δ :=
    lt_of_lt_of_le hrbound (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrσ : r < σ :=
    lt_of_lt_of_le hrbound (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨r, hr, hrT, δ / 2, half_pos hδ, ?_⟩
  intro ρ hρ hρr b hb hbρ y hy
  have hρσ : ρ < σ := lt_of_le_of_lt hρr hrσ
  have htimedist : dist (T - ρ) T < σ := by
    simpa only [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hρ] using hρσ
  have href : dist (v (T - ρ)) x < δ / 2 := by
    simpa only [hvterminal] using hvσ htimedist
  have hyref : dist y (v (T - ρ)) < δ / 2 := by
    simpa only [dist_eq_norm] using hy
  have hyst : dist y x < δ := by
    calc
      dist y x ≤ dist y (v (T - ρ)) + dist (v (T - ρ)) x :=
        dist_triangle y (v (T - ρ)) x
      _ < δ / 2 + δ / 2 := add_lt_add hyref href
      _ = δ := add_halves δ
  have hbδ : b < δ := lt_of_le_of_lt (le_trans hbρ hρr) hrδ
  have hpair : dist (b, y) (0, x) < δ := by
    rw [Prod.dist_eq]
    apply max_lt_iff.mpr
    constructor
    · simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hb] using hbδ
    · exact hyst
  simpa only [hΦzero, dist_eq_norm] using hΦδ hpair

/-- A single reserve below T/2 and one input tolerance suffice to absorb any
padding time in its whole closed interval.  This is the form used after the
finite controlled word has been fixed. -/
theorem exists_padding_reserve
    (Φ : ℝ × V → V) (v : ℝ → V) (T : ℝ) (x : V)
    (hT : 0 < T) (hΦ : ContinuousAt Φ (0, x)) (hΦzero : Φ (0, x) = x)
    (hv : ContinuousAt v T) (hvterminal : v T = x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < T / 2 ∧
      ∃ η : ℝ, 0 < η ∧
        ∀ b : ℝ, 0 ≤ b → b ≤ ρ →
          ∀ y : V, ‖y - v (T - ρ)‖ < η → ‖Φ (b, y) - x‖ < ε := by
  obtain ⟨r, hr, hrT, η, hη, h⟩ :=
    uniform_padding_near_terminal Φ v T x hT hΦ hΦzero hv hvterminal ε hε
  exact ⟨r, hr, hrT, η, hη, h r hr le_rfl⟩

/-- The unperturbed version gives uniform endpoint convergence as the reserve
tends to zero: for every epsilon all sufficiently small positive reserves work,
with the bound holding for every `b ∈ [0,ρ]`. -/
theorem uniform_reference_padding
    (Φ : ℝ × V → V) (v : ℝ → V) (T : ℝ) (x : V)
    (hT : 0 < T) (hΦ : ContinuousAt Φ (0, x)) (hΦzero : Φ (0, x) = x)
    (hv : ContinuousAt v T) (hvterminal : v T = x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < T / 2 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
        ∀ b : ℝ, 0 ≤ b → b ≤ ρ → ‖Φ (b, v (T - ρ)) - x‖ < ε := by
  obtain ⟨r, hr, hrT, η, hη, h⟩ :=
    uniform_padding_near_terminal Φ v T x hT hΦ hΦzero hv hvterminal ε hε
  refine ⟨r, hr, hrT, ?_⟩
  intro ρ hρ hρr b hb hbρ
  apply h ρ hρ hρr b hb hbρ (v (T - ρ))
  simpa only [sub_self, norm_zero] using hη

end Padding
end FlowAnalysis
