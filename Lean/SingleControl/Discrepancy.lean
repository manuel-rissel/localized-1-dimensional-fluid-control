module
public import SingleControl.Coupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Total discrepancy of the coarse transition areas -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Finset

variable {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {a : X → Option I} {b c : Y → Option I} {v : ℝ}
    {A : Set (X → X)} [Fintype I] [IsFiniteMeasure ν]

theorem added_area (hb : EqualCells ν v b) (hc : EqualCells ν v c) (hv : 0 < v) :
    (∑ i, ∑ j, |v * fill (weights ν v b c) i j - mass ν b c i j|) ≤ ν.real (hole c) := by
  have h := weights_sub hb hc hv
  apply le_trans _ (missing_le hb hc hv)
  rw [← h.added]
  simp only [Finset.mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : mass ν b c i j = v * weights ν v b c i j :=
    (mul_div_cancel₀ _ hv.ne').symm
  rw [he,← mul_sub,abs_of_nonneg (mul_nonneg hv.le (sub_nonneg.mpr (h.le_fill i j)))]

variable [IsFiniteMeasure μ] [DecidableEq I]

theorem Refinements.match_coupling (ha : Refinements μ A v a) (hv : 0 < v)
    (hi : id ∈ A) (hm : ∀ f ∈ A, ∀ g ∈ A, f ∘ g ∈ A)
    (hb : EqualCells ν v b) (hc : EqualCells ν v c) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ A, MeasurePreserving f μ μ ∧
      (∑ i, ∑ j, |mass μ a (a ∘ f) i j - mass ν b c i j|) ≤ ε + ν.real (hole c) := by
  let n := (Fintype.card I:ℝ)
  let δ := ε / (n*n+1)
  have hp : 0 < n*n+1 := by have := mul_self_nonneg n; linarith
  have hd : 0 < δ := div_pos he hp
  let M := fill (weights ν v b c)
  obtain ⟨f,hf,hf',h⟩ := ha.approximate hv hi hm (weights_sub hb hc hv).complete hd
  refine ⟨f,hf,hf',?_⟩
  calc
    _ ≤ ∑ i, ∑ j, (δ + |v * M i j - mass ν b c i j|) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      exact (abs_sub_le _ _ _).trans (add_le_add_left (h i j).le _)
    _ ≤ _ := by
      simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      refine add_le_add ?_ (added_area hb hc hv)
      change n * (n * δ) ≤ ε
      have heq : δ * (n*n+1) = ε := div_mul_cancel₀ ε hp.ne'
      nlinarith

end SingleControl.Grid
