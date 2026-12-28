module
public import SingleControl.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform pairing error in terms of coarse cell oscillation -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Finset

variable {X I : Type} [MeasurableSpace X] {μ : Measure X} [Fintype I]
    {a b : X → Option I} {h g : X → ℝ} {u w : I → ℝ} {v M δ : ℝ}

theorem sample_bound {A B : I → I → ℝ} (hu : ∀ i, |u i| ≤ M)
    (hw : ∀ j, |w j| ≤ M) (hm : 0 ≤ M) :
    |sample A u w - sample B u w| ≤ (∑ i, ∑ j, |A i j - B i j|) * M^2 := by
  simp only [sample,← sum_sub_distrib,Finset.sum_mul,← sub_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_mul,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hu i) (hw j) (abs_nonneg _) hm) (abs_nonneg _)

variable [IsFiniteMeasure μ]

theorem sample_error (ha : EqualCells μ v a) (hb : EqualCells μ v b)
    (hh : Test a h u M δ) (hg : Test b g w M δ) (hm : 0 ≤ M) (hd : 0 ≤ δ) :
    |(∫ x, h x * g x ∂μ) - sample (mass μ a b) u w| ≤
      μ.real univ * (2*M*δ) + μ.real (hole a) * M^2 + μ.real (hole b) * M^2 := by
  have hi : Integrable (fun x => h x * g x) μ := by
    refine (integrable_const (M^2)).mono' (hh.meas.mul hg.meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,sq]
    exact mul_le_mul (hh.bound x) (hg.bound x) (abs_nonneg _) hm
  have hI := (integrable_const (μ := μ) (M^2)).indicator ha.hole_meas
  have hJ := (integrable_const (μ := μ) (M^2)).indicator hb.hole_meas
  have hK := integrable_const (μ := μ) (2*M*δ)
  obtain ⟨hb',he⟩ := block_integral ha hb u w
  rw [← he,← integral_sub hi hb',← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le ((hK.add hI).add hJ) _)
  · rw [integral_add' (hK.add hI) hJ,integral_add' hK hI,integral_const,
        integral_indicator_const _ ha.hole_meas,integral_indicator_const _ hb.hole_meas]
    exact le_rfl
  · exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs]
      exact block_error hh hg hm hd x)

end SingleControl.Grid
