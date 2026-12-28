module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSobolevDensity
public import FlowAnalysis.SobolevScale
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! Quantitative Fourier tails in the genuine torus Sobolev scale. -/

noncomputable section

namespace FlowAnalysis.SobolevFourierTail

open Set Filter FourierLeray TorusFourier TorusSobolev RealSobolevDensity SobolevScale
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

/-- A finite box of integral frequencies, including the mean. -/
def box (N : ℕ) : Finset Frequency :=
  Fintype.piFinset (fun _ : Fin 2 =>
    Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ))

theorem mem_box (N : ℕ) (k : Frequency) :
    k ∈ box N ↔ ∀ j, -(N + 1 : ℤ) ≤ k j ∧ k j ≤ (N + 1 : ℤ) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

theorem weight_one_le_outside {N : ℕ} {k : Frequency} (hk : k ∉ box N) :
    (N : ℝ) + 1 ≤ sobolevWeight 1 k := by
  have hex : ∃ j, ¬ (-(N + 1 : ℤ) ≤ k j ∧ k j ≤ (N + 1 : ℤ)) := by
    simpa only [mem_box, not_forall] using hk
  obtain ⟨j, hj⟩ := hex
  have habs : (N : ℝ) + 1 ≤ |(k j : ℝ)| := by
    by_cases hlo : -(N + 1 : ℤ) ≤ k j
    · have hhi : (N + 1 : ℤ) < k j := lt_of_not_ge (fun h => hj ⟨hlo, h⟩)
      have hcast : (N : ℝ) + 1 < (k j : ℝ) := by exact_mod_cast hhi
      exact hcast.le.trans (le_abs_self _)
    · have hlt : k j < -(N + 1 : ℤ) := lt_of_not_ge hlo
      have hcast : (k j : ℝ) < -((N : ℝ) + 1) := by exact_mod_cast hlt
      have hn : (N : ℝ) + 1 ≤ -(k j : ℝ) := by linarith
      exact hn.trans (neg_le_abs _)
  exact habs.trans (frequency_abs_le_weight_one k j)

theorem truncate_norm_le (s : ℝ) (S : Finset Frequency) (u : Sobolev s) :
    ‖truncate s S u.val‖ ≤ ‖u‖ := by
  classical
  apply le_trans (norm_le_of_multiplier (truncate s S u.val) u
    (fun k => if k ∈ S then 1 else 0) zero_le_one ?_ ?_)
    (by rw [one_mul])
  · intro k
    change fourier (truncateL2 S u.val) k = _
    rw [truncateL2_fourier]
    by_cases hk : k ∈ S <;> simp [hk]
  · intro k
    split_ifs
    · simp only [norm_one, mul_one, one_mul, le_refl]
    · simp only [norm_zero, mul_zero, one_mul]
      exact (sobolevWeight_pos _ _).le

/-- One extra Sobolev derivative makes the discarded Fourier tail uniformly
small, even when the input field itself varies with the cutoff. -/
theorem tail_norm_le {s : ℝ} {N : ℕ} {S : Finset Frequency}
    (hS : box N ⊆ S) (u : Sobolev s) (v : Sobolev (s + 1))
    (huv : u.val = v.val) :
    ‖u - truncate s S u.val‖ ≤ ((N : ℝ) + 1)⁻¹ * ‖v‖ := by
  classical
  apply norm_le_of_multiplier (u - truncate s S u.val) v
    (fun k => if k ∈ S then 0 else 1) (by positivity)
  · intro k
    change fourier (u.val - truncateL2 S u.val) k = _
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, truncateL2_fourier, huv]
    split_ifs <;> simp
  · intro k
    by_cases hk : k ∈ S
    · simp only [ite_eq_left hk, norm_zero, mul_zero]
      exact mul_nonneg (by positivity) (sobolevWeight_pos _ _).le
    · simp only [ite_eq_right hk, norm_one, mul_one, sobolevWeight_add]
      have hw := weight_one_le_outside (fun h => hk (hS h))
      have hpos : 0 < (N : ℝ) + 1 := by positivity
      have hmul : 1 ≤ ((N : ℝ) + 1)⁻¹ * sobolevWeight 1 k := by
        rw [inv_mul_eq_div]
        exact (one_le_div hpos).mpr hw
      nlinarith [mul_le_mul_of_nonneg_left hmul (sobolevWeight_pos s k).le]

theorem symmetric_tail_norm_le {s : ℝ} (N : ℕ)
    (u : Sobolev s) (v : Sobolev (s + 1)) (huv : u.val = v.val) :
    ‖u - truncate s (symmetricSet (box N)) u.val‖ ≤ ((N : ℝ) + 1)⁻¹ * ‖v‖ :=
  tail_norm_le (subset_symmetricSet (box N)) u v huv

theorem inverse_radius_tendsto_zero :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop

/-- A bounded family in the next Sobolev order has vanishing tails uniformly
over an arbitrary parameter set. -/
theorem tail_tendstoUniformlyOn {α : Type*} {s M : ℝ} {A : Set α}
    (u : ℕ → α → Sobolev s) (v : ℕ → α → Sobolev (s + 1))
    (huv : ∀ N x, (u N x).val = (v N x).val)
    (hbound : ∀ N x, x ∈ A → ‖v N x‖ ≤ M) :
    TendstoUniformlyOn
      (fun N x => u N x - truncate s (symmetricSet (box N)) (u N x).val)
      (fun _ => 0) atTop A := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ht : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using inverse_radius_tendsto_zero.mul_const M
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with N hN
  intro x hx
  rw [dist_zero_left]
  exact lt_of_le_of_lt ((symmetric_tail_norm_le N (u N x) (v N x) (huv N x)).trans
    (mul_le_mul_of_nonneg_left (hbound N x hx) (by positivity))) hN

end FlowAnalysis.SobolevFourierTail
