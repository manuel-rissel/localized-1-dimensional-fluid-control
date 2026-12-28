module

public import SingleControl.PulseWeighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From slot moments to the continuous integrated trace

A quadrature bound applies directly to the time-weighted impulse in
each slot. There is no restriction on the choice of time origin.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.ListData
open Set Real Filter Topology MeasureTheory

variable {x y R : ℝ} {ρ : ℝ → ℝ}

theorem quadrature {n : ℕ} {h ε : ℝ} (hh : 0 < h) (hn : x+n*h = y)
    {a : Fin n → ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    (ha : ∀ i : Fin n, ∀ t ∈ interval x h i, |a i/h - F t| ≤ ε) :
    |(∑ i, a i) - ∫ t in x..y, F t| ≤ ε * (y-x) := by
  let z (k : ℕ) := x+h*k
  have h₀ : z 0 = x := by simp [z]
  have hz : z n = y := by unfold z; rw [mul_comm,hn]
  have hd (k : ℕ) : z (k+1) = z k+h := by simp [z,mul_add,add_assoc]
  have he := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := n) (a := z)
    (fun _ _ => hF.intervalIntegrable _ _)
  rw [h₀,hz,Finset.sum_range] at he
  rw [← he,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin n, ε*h) (Finset.sum_le_sum ?_) ?_
  · intro i _
    have hi : ‖∫ t in z i.val..z (i.val+1), (a i/h - F t)‖ ≤
        ε * |z (i.val+1) - z i.val| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [hd,uIoc_of_le (le_add_of_nonneg_right hh.le)] at ht
      rw [Real.norm_eq_abs]
      exact ha i t (Ioc_subset_Icc_self ht)
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hF.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,
      show z (i.val+1) - z i.val = h by rw [hd,add_sub_cancel_left],
      abs_of_pos hh,mul_div_cancel₀ _ hh.ne'] at hi
    exact hi
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← hn]
    exact le_of_eq (by ring)

variable {m : ℕ} (d : ListData m)

theorem weighted_limit (D : Fin m → ℝ) (P : Fin m → ℝ → ℝ)
    (hp : ∀ j, Tendsto (fun r => P j r / r) (𝓝[>] 0) (𝓝 (-D j)))
    (hg : ∀ j, Continuous (d.rate j)) (hr : Continuous ρ)
    (hR : 0 ≤ R) (hb : ∀ t ∈ Icc x y, |ρ t| ≤ R)
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {h : κ → ℝ}
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h l (𝓝 0)) :
    Tendsto (fun n => ∑ j : Fin m, ∑ i : Fin (N n),
      -ρ (ending x (h n) (i,j)) * P j (d.slots x (h n) (h₀ n) (i,j)).r)
      l (𝓝 (∫ t in x..y, ∑ j, ρ t * d.rate j t * D j)) := by
  have hc (j : Fin m) : Continuous (fun t => ρ t * d.rate j t * D j) :=
    (hr.mul (hg j)).mul continuous_const
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable _ _)]
  apply tendsto_finsetSum
  intro j _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (|y-x|+1)
  have hη : 0 < η := by unfold η; positivity
  have he : η*(|y-x|+1) = ε := div_mul_cancel₀ _ (by positivity)
  have h' : Tendsto h l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall h₀⟩
  filter_upwards [h'.eventually (d.weighted_slot j _ _ (hp j) (hg j) hr hR hb hη)] with n hn'
  rw [Real.dist_eq]
  refine (quadrature (h₀ n) (hn n) (hc j)
    (fun i t hmem => (hn' (h₀ n) (N n) (hn n).le i t hmem).le)).trans_lt ?_
  rw [← he]
  exact mul_lt_mul_of_pos_left (lt_add_of_le_of_pos (le_abs_self _) zero_lt_one) hη

end SingleControl.Pulse.ListData
