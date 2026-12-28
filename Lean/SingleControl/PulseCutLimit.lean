module

public import SingleControl.PulseCutQuadrature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Partial sums of packet moments

Convergence holds for the cumulative contribution of all packets whose
endpoint precedes or equals a prescribed observation time.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.ListData
open Set Real Filter Topology MeasureTheory

variable {m : ℕ} (d : ListData m) {x y : ℝ}

theorem end_mem_left_open {n : ℕ} (x : ℝ) {h : ℝ} (hh : 0 < h) (i : Fin n) (j : Fin m) :
    ending x h (i,j) ∈ Ioc (x+h*i.val) (x+h*i.val+h) := by
  refine ⟨?_,(end_mem x hh i j).2⟩
  rw [phase_eq]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (lt_add_of_pos_right _ (by positivity)) hh) _

theorem cut_limit (D : Fin m → ℝ) (P : Fin m → ℝ → ℝ)
    (hp : ∀ j, Tendsto (fun r => P j r / r) (𝓝[>] 0) (𝓝 (-D j)))
    (hg : ∀ j, Continuous (d.rate j))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {h : κ → ℝ}
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h l (𝓝 0)) (τ : ℝ) :
    Tendsto (fun n => ∑ j : Fin m, ∑ i : Fin (N n),
      if ending x (h n) (i,j) ≤ τ then -P j (d.slots x (h n) (h₀ n) (i,j)).r else 0)
      l (𝓝 (∫ t in Ioc x y ∩ Iic τ, ∑ j, d.rate j t * D j)) := by
  have hc (j : Fin m) : Continuous (fun t => d.rate j t * D j) :=
    (hg j).mul continuous_const
  rw [integral_finsetSum _ (fun j _ => (hc j).integrableOn_Icc.mono_set
    (inter_subset_left.trans Ioc_subset_Icc_self))]
  apply tendsto_finsetSum
  intro j _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / 2 / (|y-x|+1)
  have hη : 0 < η := by unfold η; positivity
  have he : η*(|y-x|+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  have h' : Tendsto h l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall h₀⟩
  let B := d.G*|D j|
  have hB : 0 ≤ B := mul_nonneg d.nonneg (abs_nonneg _)
  have hb (t : ℝ) (_ : t ∈ Icc x y) : |d.rate j t * D j| ≤ B := by
    rw [abs_mul,abs_of_nonneg (d.weights j t).1]
    exact mul_le_mul_of_nonneg_right (d.weights j t).2 (abs_nonneg _)
  have hf := d.weighted_slot (x := x) (y := y) (ρ := fun _ => 1) j _ _ (hp j) (hg j)
    continuous_const zero_le_one (by simp) hη
  have ht' : Tendsto (fun n => B*h n) l (𝓝 0) := by simpa using ht.const_mul B
  filter_upwards [h'.eventually hf,ht'.eventually (gt_mem_nhds (half_pos hε))] with n h₁ h₂
  rw [Real.dist_eq]
  refine (cut_quadrature (h₀ n) (hn n) (hc j) hη.le hB hb
    (a := fun i => -P j (d.slots x (h n) (h₀ n) (i,j)).r) ?_
    (fun i => end_mem_left_open x (h₀ n) i j) τ).trans_lt ?_
  · intro i t hmem
    simpa using (h₁ (h₀ n) (N n) (hn n).le i t hmem).le
  · have he' := mul_lt_mul_of_pos_left
      (lt_add_of_le_of_pos (le_abs_self (y-x)) zero_lt_one) hη
    linarith

end SingleControl.Pulse.ListData
