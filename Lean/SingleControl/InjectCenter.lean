module
public import SingleControl.Contraction
public import SingleControl.GridKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Centering the finite list of packet observables -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter Matrix SingleControl.Ages
open scoped Topology
set_option maxHeartbeats 300000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {n : ℕ} {w g h P : Fin (n+1) → X → ℝ} {A R B W M δ : ℝ}


def rowMean (μ : Measure X) (A : ℝ) (g : X → ℝ) : ℝ := (∫ x, g x ∂μ)/A

def centeredRows (μ : Measure X) (A δ : ℝ) (g : Fin (n+1) → X → ℝ) (i : Fin (n+1)) (x : X) :=
  if i = 0 then 1 else δ * (g i x - rowMean μ A (g i))

structure Tests (g : Fin (n+1) → X → ℝ) (R : ℝ) : Prop where
  one : ∀ x, g 0 x = 1
  meas : ∀ i, Measurable (g i)
  bound : ∀ i x, |g i x| ≤ R

theorem Tests.integrable (hg : Tests g R) (μ : Measure X) [IsFiniteMeasure μ] (i) :
    Integrable (g i) μ := (integrable_const R).mono' (hg.meas i).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg.bound _ x)

omit [IsFiniteMeasure μ] in
theorem Tests.product (hg : Tests g R) {f : X → ℝ} (hf : Integrable f μ) (i) :
    Integrable (fun x => g i x*f x) μ :=
  (hf.norm.const_mul R).mono' ((hg.meas i).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      change ‖g i x*f x‖ ≤ R*‖f x‖
      rw [norm_mul,Real.norm_eq_abs (g i x)]
      exact mul_le_mul_of_nonneg_right (hg.bound _ _) (norm_nonneg _))

omit [IsFiniteMeasure μ] in
theorem area (hw : Centered μ A w) : μ.real univ = A := by
  have h := hw.mean 0
  simpa only [hw.unit,integral_const,smul_eq_mul,mul_one,ite_true] using h

theorem Tests.mean_bound (hw : Centered μ A w) (hg : Tests g R) (i) :
    |rowMean μ A (g i)| ≤ R := by
  have h := norm_integral_le_of_norm_le (integrable_const R (μ := μ))
    (Eventually.of_forall fun x => (Real.norm_eq_abs (g i x)).le.trans (hg.bound i x))
  rw [Real.norm_eq_abs,integral_const,smul_eq_mul,area hw,mul_comm A] at h
  rw [rowMean,abs_div,abs_of_pos hw.positive]
  exact (div_le_iff₀ hw.positive).mpr h

theorem zero_mean (hw : Centered μ A w) (hg : Tests g R) (δ : ℝ) :
    Centered μ A (centeredRows μ A δ g) := by
  refine ⟨hw.positive,by simp [centeredRows],?_,?_⟩
  · intro i
    unfold centeredRows
    by_cases hi : i = 0
    · simp only [hi,ite_true]
      exact integrable_const _
    simp only [hi,ite_false]
    exact ((hg.integrable μ i).sub (integrable_const _)).const_mul _
  · intro i
    by_cases hi : i = 0
    · simp [centeredRows,hi,area hw]
    simp only [centeredRows,hi,ite_false]
    rw [integral_const_mul,integral_sub (hg.integrable μ i) (integrable_const _),
      integral_const,smul_eq_mul,area hw,rowMean,mul_div_cancel₀ _ hw.positive.ne',
      sub_self,mul_zero]

theorem center_bound (hw : Centered μ A w) (hg : Tests g R) (hd : 0 < δ)
    {i : Fin (n+1)} (hi : i ≠ 0) (x : X) : |centeredRows μ A δ g i x| ≤ δ*(2*R) := by
  rw [centeredRows,ite_eq_right hi,abs_mul,abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    ((add_le_add (hg.bound i x) (hg.mean_bound hw i)).trans_eq (two_mul _).symm)) hd.le

theorem tests_centered (hw : Centered μ A w) (hg : Tests g R) (hd : 0 < δ) :
    Tests (centeredRows μ A δ g) (max 1 (δ*(2*R))) := by
  refine ⟨by simp [centeredRows],?_,?_⟩
  · intro i
    unfold centeredRows
    by_cases hi : i = 0
    · simp only [hi,ite_true]
      exact measurable_const
    · simp only [hi,ite_false]
      exact measurable_const.mul ((hg.meas i).sub measurable_const)
  · intro i x
    by_cases hi : i = 0
    · simp [centeredRows,hi]
    exact (center_bound hw hg hd hi x).trans (le_max_right _ _)

end SingleControl.Injection
