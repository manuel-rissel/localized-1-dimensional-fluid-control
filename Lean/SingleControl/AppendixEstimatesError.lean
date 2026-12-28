module
public import SingleControl.AppendixEstimatesEnergy

/-! Integrable estimates for the regularized energy derivatives. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (T : GelfandTriple (V := X) (H := Y))
local notation "μ" => volume.restrict (Icc a b)
local notation "D" => StrongDual ℝ X

theorem pairing_integrable (q : Lp D 2 μ) (u : Lp X 2 μ) (L : X →L[ℝ] X) :
    IntegrableOn (fun t => q t (L (u t))) (Icc a b) := by
  have hc : Continuous (fun p : D × X => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  exact ((Lp.memLp q).norm.integrable_mul (L.comp_memLp u).norm).mono'
    (hc.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable q).prodMk (L.comp_memLp u).aestronglyMeasurable))
    (Eventually.of_forall fun t => (q t).le_opNorm _)

theorem norm_between {f g : ℝ → ℝ} (hi : IntegrableOn f (Icc a b))
    (hj : IntegrableOn g (Icc a b)) (h : ∀ r, ‖f r‖ ≤ g r)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖∫ r in s..t, f r‖ ≤ ∫ r in Icc a b, g r := by
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have hsub := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
  exact (integral_mono_measure (Measure.restrict_mono_set _ hsub)
    (ae_of_all _ fun _ => norm_nonneg _) hi.norm).trans (integral_mono hi.norm hj h)

variable [CompleteSpace X]

def error (q : Lp D 2 μ) (u : Lp X 2 μ) (n : ℕ) (t : ℝ) :=
  ‖q t‖ * ‖regular T n (u t) - u t‖

theorem error_integrable (q : Lp D 2 μ) (u : Lp X 2 μ) (n : ℕ) :
    IntegrableOn (error T q u n) (Icc a b) :=
  (Lp.memLp q).norm.integrable_mul (((regular T n).comp_memLp u).sub (Lp.memLp u)).norm

theorem error_limit (q : Lp D 2 μ) (u : Lp X 2 μ) :
    Tendsto (fun n => ∫ r in Icc a b, error T q u n r) atTop (𝓝 0) := by
  have hi := ((Lp.memLp q).norm.integrable_mul (Lp.memLp u).norm).add
    ((Lp.memLp q).norm.integrable_mul (Lp.memLp u).norm)
  rw [← show (∫ _ in Icc a b, (0:ℝ)) = 0 by simp]
  apply tendsto_integral_of_dominated_convergence _ (fun n => (error_integrable T q u n).1) hi
  · intro n
    filter_upwards with r
    change ‖‖q r‖ * ‖regular T n (u r) - u r‖‖ ≤ ‖q r‖ * ‖u r‖ + ‖q r‖ * ‖u r‖
    rw [Real.norm_of_nonneg (by positivity),← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (regular_contract T n _) le_rfl)) (norm_nonneg _)
  · filter_upwards with r
    simpa only [error,sub_self,norm_zero,mul_zero] using
      (((regular_tendsto T (u r)).sub_const (u r)).norm.const_mul ‖q r‖)

theorem one_error (q : Lp D 2 μ) (u : Lp X 2 μ) (n : ℕ) (t : ℝ) :
    ‖q t (regular T n (regular T n (u t))) - q t (u t)‖ ≤ 2 * error T q u n t := by
  rw [← map_sub]
  refine ((q t).le_opNorm _).trans ?_
  rw [error,mul_left_comm (2:ℝ),two_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (regular T n (u t)) _).trans
    (add_le_add (by rw [← map_sub]; exact regular_contract T n _) le_rfl)

theorem two_error (q : Lp D 2 μ) (u : Lp X 2 μ) (m n : ℕ) (t : ℝ) :
    ‖q t ((regular T m - regular T n) ((regular T m - regular T n) (u t)))‖ ≤
      2 * (error T q u m t + error T q u n t) := by
  refine ((q t).le_opNorm _).trans ?_
  rw [error,error,← mul_add,mul_left_comm (2:ℝ),two_mul,sub_apply,sub_apply]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := norm_sub_le_norm_sub_add_norm_sub (regular T m (u t)) (u t) (regular T n (u t))
  rw [norm_sub_rev (u t) (regular T n (u t))] at h
  exact (norm_sub_le _ _).trans
    (add_le_add ((regular_contract T m _).trans h) ((regular_contract T n _).trans h))

end SingleControl.AppendixEstimates
