module
public import SingleControl.AppendixEstimatesGrid

/-! A finite net of grid values controls the time-integrated error. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {E : Type*} [MetricSpace E] {u v : ℝ → E} {f : ℝ → ℝ}

def grid (a δ : ℝ) (k : ℕ) := a + k * δ

theorem grid_succ (a δ : ℝ) (k : ℕ) : grid a δ (k+1) - grid a δ k = δ := by
  simp [grid,add_mul]

theorem grid_end {N : ℕ} (h : N * δ = b-a) : grid a δ N = b := by
  rw [grid,h,add_sub_cancel]

theorem grid_in {N k : ℕ} (h : N * δ = b-a) (hd : 0 ≤ δ) (hk : k ≤ N) :
    grid a δ k ∈ Icc a b := by
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [← grid_end h]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd)

theorem grid_bound {N : ℕ} (h : N * δ = b-a) (hd : 0 ≤ δ)
    (hu : Variation a b V u) (hv : Variation a b V v)
    (hf : ∀ᵐ t ∂volume.restrict (Icc a b), f t ≤ C * dist (u t) (v t)) (hc : 0 ≤ C)
    (hi : IntegrableOn f (Icc a b))
    (hs : ∀ k : Fin N, ∃ s ∈ Icc (grid a δ k) (grid a δ (k.val+1)),
      ∃ r ∈ Icc (grid a δ k) (grid a δ (k.val+1)), dist (u s) (v r) ≤ η) :
    (∫ t in Icc a b, f t) ≤ C * (δ * (V+V) + (b-a)*η) := by
  obtain ⟨p,hp,hp'⟩ := hu
  obtain ⟨q,hq,hq'⟩ := hv
  let x := grid a δ
  have hm (k) : x k ≤ x (k+1) := sub_nonneg.mp ((grid_succ a δ k).symm ▸ hd)
  have h₀ : x 0 = a := by simp [x,grid]
  have hN : x N = b := grid_end h
  have hab : a ≤ b := (grid_in h hd le_rfl).1.trans (grid_in h hd le_rfl).2
  have hh (k : ℕ) (hk : k < N) : IntervalIntegrable f volume (x k) (x (k+1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hm k)).mpr
      (hi.mono_set (Icc_subset_Icc (grid_in h hd hk.le).1 (grid_in h hd hk).2))
  have he := intervalIntegral.sum_integral_adjacent_intervals hh
  rw [h₀,hN] at he
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,← he]
  have hb (k) (hk : k ∈ Finset.range N) :
      (∫ t in x k..x (k+1), f t) ≤
        δ * (C * ((p (x (k+1)) - p (x k)) + (q (x (k+1)) - q (x k)) + η)) := by
    have hn := Finset.mem_range.mp hk
    have hh' := cell_bound hp hq hf hc (grid_in h hd hn.le).1 (hm k)
      (grid_in h hd hn).2 (hh k hn) (hs ⟨k,hn⟩)
    rwa [show x (k+1) - x k = δ from grid_succ a δ k] at hh'
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_range_sub (fun k => p (x k)),Finset.sum_range_sub (fun k => q (x k)),
    h₀,hN,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hp' hq') (le_refl (N*η))) hc) hd).trans ?_
  rw [← h]
  exact le_of_eq (by ring)

theorem mesh (hab : a < b) (hc : 0 ≤ C) (hv : 0 ≤ V) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ δ η : ℝ, N * δ = b-a ∧ 0 < δ ∧ 0 < η ∧
      C * (δ * (V+V) + (b-a)*η) < ε^2 := by
  have ht := sub_pos.mpr hab
  let Q := C*(V+V+(b-a))
  have hQ : 0 ≤ Q := by unfold Q; positivity
  let η := ε^2/(Q+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/η)
  have hn : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  refine ⟨N,(b-a)/N,η,mul_div_cancel₀ _ hn.ne',by positivity,hη,?_⟩
  have he : (b-a)/N ≤ η :=
    (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hη).mp hN).le)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right he (add_nonneg hv hv)) (le_refl ((b-a)*η))) hc).trans_lt ?_
  have hf : η*(Q+1) = ε^2 := div_mul_cancel₀ _ (by positivity)
  unfold Q at hf
  linarith

end SingleControl.AppendixEstimates
