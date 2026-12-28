module
public import SingleControl.AppendixEstimatesPrimitive

/-! L² derivatives give bounded variation and a square-root modulus in the dual. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E}
local notation "μ" => volume.restrict (Icc a b)

def curve (q : Lp E 2 μ) (c : E) (t : ℝ) := c + ∫ s in a..t, q s

omit [NormedSpace ℝ E] in
theorem int_between {g : ℝ → E} (hg : IntegrableOn g (Icc a b))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    IntervalIntegrable g volume x y :=
  (hg.mono_set (uIcc_subset_Icc hx hy)).intervalIntegrable

theorem increment (q : Lp E 2 μ) (c : E) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    curve q c y - curve q c x = ∫ t in x..y, q t := by
  have hi := (Lp.memLp q).integrable (by norm_num)
  have ha := left_mem_Icc.mpr (hx.1.trans hx.2)
  rw [curve,curve,add_sub_add_left_eq_sub,intervalIntegral.integral_interval_sub_left
    (int_between hi ha hy) (int_between hi ha hx)]

theorem half (q : Lp E 2 μ) (c : E) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖curve q c y - curve q c x‖ ≤ √|y-x| * ‖q‖ := by
  rw [increment q c hx hy]
  exact LocalizedBoundary.GalerkinTime.norm_intervalIntegral_coeFn_L2_restrict_Icc_le q hx hy

theorem curve_cont (q : Lp E 2 μ) (c : E) (hab : a ≤ b) :
    ContinuousOn (curve q c) (Icc a b) := by
  have hi : IntegrableOn (⇑q) (uIcc a b) :=
    by rw [uIcc_of_le hab]; exact (Lp.memLp q).integrable (by norm_num)
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hab] at hc
  exact continuousOn_const.add hc

theorem primitive_variation (hab : a ≤ b) (q : Lp E 2 μ) (c : E) (h : ‖q‖ ≤ M) :
    Variation a b (√(b-a)*M) (curve q c) := by
  let p := (Lp.memLp q).norm.toLp (fun t => ‖q t‖)
  have he : ⇑p =ᵐ[μ] (fun t => ‖q t‖) := MemLp.coeFn_toLp _
  have hq : ‖p‖ = ‖q‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Lp.norm_sq_eq_integral_norm_sq,Lp.norm_sq_eq_integral_norm_sq]
    exact integral_congr_ae (he.mono fun t ht => by simp [ht])
  refine ⟨curve p 0,?_,?_⟩
  · intro x y hx hxy hy
    have h₁ : x ∈ Icc a b := ⟨hx,hxy.trans hy⟩
    have h₂ : y ∈ Icc a b := ⟨hx.trans hxy,hy⟩
    rw [dist_eq_norm,increment q c h₁ h₂,increment p 0 h₁ h₂]
    refine intervalIntegral.norm_integral_le_integral_norm hxy |>.trans_eq ?_
    exact intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset
        (uIoc_subset_uIcc.trans (uIcc_subset_Icc h₁ h₂)) he.symm)
  · have hi := half p 0 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    rw [abs_of_nonneg (sub_nonneg.mpr hab),hq,Real.norm_eq_abs] at hi
    exact (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)))

end SingleControl.AppendixEstimates
