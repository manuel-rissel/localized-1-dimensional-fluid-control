module

public import Boundary.ModeEquation

/-!
# Testing a convergent sequence of stresses

An L¹-in-time error controls every primitive of the pairing against a
fixed spatial L² test, with the same estimate at every endpoint.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω : Set Plane} {T t : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- The estimate uses only the L¹ norm of the difference in time. -/
theorem pair_error (ht : t ∈ Icc 0 T) (b : H Ω) (u w : Lp (H Ω) 2 τ) :
    ‖(∫ r in (0:ℝ)..t, (innerSL ℝ b).compLpL 2 τ u r) -
      ∫ r in (0:ℝ)..t, (innerSL ℝ b).compLpL 2 τ w r‖ ≤
      ‖b‖ * ∫ r, ‖u r - w r‖ ∂τ := by
  let L := (innerSL ℝ b).compLpL 2 τ
  have hi (v : Lp (H Ω) 2 τ) : Integrable (L v) τ :=
    (Lp.memLp _).integrable (by norm_num)
  have hm : volume.restrict (Ioc (0:ℝ) t) ≤ τ :=
    Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hd : Integrable (fun r => ‖u r - w r‖) τ :=
    (((Lp.memLp u).integrable (by norm_num)).sub
      ((Lp.memLp w).integrable (by norm_num))).norm
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
    ← integral_sub ((hi u).mono_measure hm) ((hi w).mono_measure hm)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_measure hm (ae_of_all _ fun _ => norm_nonneg _)
    ((hi u).sub (hi w)).norm).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae ((hi u).sub (hi w)).norm (hd.const_mul _)
  filter_upwards [(innerSL ℝ b).coeFn_compLpL u,(innerSL ℝ b).coeFn_compLpL w] with r hu hw
  change ‖(innerSL ℝ b).compLpL 2 τ u r - (innerSL ℝ b).compLpL 2 τ w r‖ ≤ _
  rw [hu,hw,← map_sub]
  exact norm_inner_le_norm b (u r - w r)

theorem pair_limit (ht : t ∈ Icc 0 T) (b : H Ω)
    (u : ℕ → Lp (H Ω) 2 τ) (w : Lp (H Ω) 2 τ)
    (hu : Tendsto (fun n => ∫ r, ‖u n r - w r‖ ∂τ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r in (0:ℝ)..t, (innerSL ℝ b).compLpL 2 τ (u n) r) atTop
      (𝓝 (∫ r in (0:ℝ)..t, (innerSL ℝ b).compLpL 2 τ w r)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => pair_error ht b (u n) w) ?_
  simpa only [mul_zero] using hu.const_mul ‖b‖

end LocalizedBoundary
