module
public import SingleControl.InjectTrim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform control of the tails in every matrix entry -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter Matrix SingleControl.Ages
open scoped Topology
set_option maxHeartbeats 300000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {n : ℕ} {w g h P : Fin (n+1) → X → ℝ} {A R B W M δ : ℝ}


def excess (y : X → ℝ) (i : Fin (n+1)) (f : X → ℝ) (x : X) :=
  |y x|^(2*i.val+2)*|f x|

structure MomentBound (μ : Measure X) (B : ℝ) (y : X → ℝ) (P : Fin (n+1) → X → ℝ) : Prop where
  packet : ∀ j, Integrable (P j) μ
  high : ∀ i : Fin (n+1), ∀ j, Integrable (excess y i (P j)) μ
  estimate : ∀ i : Fin (n+1), ∀ j, (∫ x, excess y i (P j) x ∂μ) ≤ B

variable {y : X → ℝ}

omit [MeasurableSpace X] in
theorem cutoff_tail (hr : 0 < R) (i : Fin (n+1)) (x : X) :
    |trim n R y i x-raw n y i x| ≤ |y x|^(2*i.val+2)/R^2 := by
  by_cases hi : i = 0
  · simp only [trim,ite_true,raw,hi,Fin.val_zero,mul_zero,pow_zero,sub_self,abs_zero]
    positivity
  rw [trim,ite_eq_right hi,← sub_one_mul,abs_mul,raw,abs_pow]
  rcases le_total |y x| R with he|he
  · rw [chi_small hr he,sub_self,abs_zero,zero_mul]
    positivity
  have hc : |chi R (y x) - 1| ≤ 1 := by
    obtain ⟨h₀,h₁⟩ := chi_bound R (y x)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (mul_le_of_le_one_left (by positivity) hc).trans ?_
  rw [pow_add]
  exact (le_div_iff₀ (by positivity : 0 < R^2)).mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le he _) (by positivity))

omit [IsFiniteMeasure μ] in
theorem truncation_error (hr : 1 ≤ R) (hy : Measurable y) (h : MomentBound μ B y P)
    (i j : Fin (n+1)) :
    |pairing μ (trim n R y) P i j - pairing μ (raw n y) P i j| ≤ B/R^2 := by
  let f (x : X) := trim n R y i x*P j x
  let g (x : X) := raw n y i x*P j x
  have hf : Integrable f μ := (trim_tests n hr hy).product (h.packet j) i
  have hg : AEStronglyMeasurable g μ :=
    (hy.pow_const _).aestronglyMeasurable.mul (h.packet j).aestronglyMeasurable
  have he : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ excess y i (P j) x / R^2 := by
    refine Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs]
    unfold f g excess
    rw [← sub_mul,abs_mul,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (cutoff_tail (zero_lt_one.trans_le hr) i x) (abs_nonneg _)
  have hi := (h.high i j).div_const (R^2)
  have hd : Integrable (f-g) μ := hi.mono' (hf.aestronglyMeasurable.sub hg) he
  have hg' : Integrable g μ := by simpa only [sub_sub_cancel] using hf.sub hd
  change |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ _
  rw [← integral_sub hf hg',← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi he).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right (h.estimate i j) (sq_nonneg _)

end SingleControl.Injection
