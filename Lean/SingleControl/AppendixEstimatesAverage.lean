module
public import SingleControl.AppendixEstimatesGrid

/-! Exact L¹ error for interval averages on a nonuniform mesh. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ V : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {u : ℝ → E} {p : ℝ → ℝ}

theorem cell_average (ho : Oscillation a b u p) {x y : ℝ}
    (hx : a ≤ x) (hy : y ≤ b) (hxy : x < y) (hu : IntegrableOn u (Icc x y)) :
    (∫ t in Icc x y, ‖u t - ⨍ s in Icc x y, u s‖) ≤ (y-x) * (p y - p x) := by
  have hs : volume (Icc x y) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne'
  have ht := (isCompact_Icc (a := x) (b := y)).measure_lt_top (μ := volume)
  have hn (t : ℝ) (h : t ∈ Icc x y) : ‖u t - ⨍ s in Icc x y, u s‖ ≤ p y-p x := by
    have hconst : IntegrableOn (fun _ => u t) (Icc x y) := integrable_const _
    have he := setAverage_fun_sub hconst hu
    rw [setAverage_const hs ht.ne] at he
    rw [← he,setAverage_eq,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg measureReal_nonneg,
      inv_mul_le_iff₀ (by rw [Real.volume_real_Icc_of_le hxy.le]; exact sub_pos.mpr hxy),
      mul_comm]
    apply norm_setIntegral_le_of_norm_le_const ht
    intro s hs'
    rw [← dist_eq_norm]
    exact ho.cell hx hy h hs'
  have hi : IntegrableOn (fun t => ‖u t - ⨍ s in Icc x y, u s‖) (Icc x y) :=
    (hu.sub (integrable_const _)).norm
  rw [← smul_eq_mul,← Real.volume_real_Icc_of_le hxy.le,← setIntegral_const]
  exact setIntegral_mono_on hi (integrable_const _) measurableSet_Icc hn

theorem average_mesh (hu : IntegrableOn u (Icc a b)) (hv : BoundedVariationOn u (Icc a b))
    (hδ : 0 ≤ δ) {N : ℕ} (x : ℕ → ℝ) (ha : x 0 = a) (hb : x N = b)
    (hm : StrictMono x) (hd : ∀ i < N, x (i+1) - x i ≤ δ) :
    (∑ i ∈ Finset.range N, ∫ t in Icc (x i) (x (i+1)),
      ‖u t - ⨍ s in Icc (x i) (x (i+1)), u s‖) ≤
      δ * (eVariationOn u (Icc a b)).toReal := by
  obtain ⟨p,ho,hp⟩ := variation_of_bv hv le_rfl
  have he : (∑ i ∈ Finset.range N, δ*(p (x (i+1))-p (x i))) ≤
      δ * (eVariationOn u (Icc a b)).toReal := by
    rw [← Finset.mul_sum,Finset.sum_range_sub (fun i => p (x i)),ha,hb]
    exact mul_le_mul_of_nonneg_left hp hδ
  refine le_trans (Finset.sum_le_sum ?_) he
  intro i hi
  have h₀ : a ≤ x i := ha ▸ hm.monotone (Nat.zero_le i)
  have h₁ : x (i+1) ≤ b := hb ▸ hm.monotone (Finset.mem_range.mp hi)
  have h₂ := hm (Nat.lt_succ_self i)
  refine (cell_average ho h₀ h₁ h₂ (hu.mono_set (Icc_subset_Icc h₀ h₁))).trans ?_
  exact mul_le_mul_of_nonneg_right (hd i (Finset.mem_range.mp hi))
    (dist_nonneg.trans (ho _ _ h₀ h₂.le h₁))

end SingleControl.AppendixEstimates
