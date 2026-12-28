module

public import SingleControl.PulseFamily
public import SingleControl.PulseVariableRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Cumulative packet moment sums for moving program parameters

The shapes and amplitude list stay fixed. Only the sampled rate functions
vary, with uniform convergence on the active interval.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Program
open Set Real Filter Topology MeasureTheory ListData

variable {m : ℕ} {K : Type} [TopologicalSpace K] (A : Program K m)
  {x y : ℝ} {κ : Type*} {l : Filter κ} {N : κ → ℕ} {h : κ → ℝ}
  {k : κ → K} {v : K}

theorem cut_limit (D : Fin m → ℝ) (P : Fin m → ℝ → ℝ)
    (hp : ∀ j, Tendsto (fun r => P j r / r) (𝓝[>] 0) (𝓝 (-D j)))
    (hg : ∀ j, Continuous (A.g v j))
    (hk : ∀ j, TendstoUniformlyOn (fun n => A.g (k n) j) (A.g v j) l (Icc x y))
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h l (𝓝 0)) (τ : ℝ) :
    Tendsto (fun n => ∑ j : Fin m, ∑ i : Fin (N n),
      if ending x (h n) (i,j) ≤ τ then -P j ((A.data (k n)).slots x (h n) (h₀ n) (i,j)).r else 0)
      l (𝓝 (∫ t in Ioc x y ∩ Iic τ, ∑ j, A.g v j t * D j)) := by
  have hc (j : Fin m) : Continuous (fun t => A.g v j t * D j) :=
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
  let B := A.base.G*|D j|
  have hB : 0 ≤ B := mul_nonneg A.base.nonneg (abs_nonneg _)
  have hb (t : ℝ) (_ : t ∈ Icc x y) : |A.g v j t * D j| ≤ B := by
    rw [abs_mul,abs_of_nonneg (A.bounded v j t).1]
    exact mul_le_mul_of_nonneg_right (A.bounded v j t).2 (abs_nonneg _)
  have hf := A.slot_limit j _ _ (hp j) (hg j) (hk j) h₀ hn ht hη
  have ht' : Tendsto (fun n => B*h n) l (𝓝 0) := by simpa using ht.const_mul B
  filter_upwards [hf,ht'.eventually (gt_mem_nhds (half_pos hε))] with n h₁ h₂
  rw [Real.dist_eq]
  refine (cut_quadrature (h₀ n) (hn n) (hc j) hη.le hB hb
    (a := fun i => -P j ((A.data (k n)).slots x (h n) (h₀ n) (i,j)).r) ?_
    (fun i => end_mem_left_open x (h₀ n) i j) τ).trans_lt ?_
  · intro i t hmem
    exact (h₁ i t hmem).le
  · have he' := mul_lt_mul_of_pos_left
      (lt_add_of_le_of_pos (le_abs_self (y-x)) zero_lt_one) hη
    linarith

end SingleControl.Pulse.Program
