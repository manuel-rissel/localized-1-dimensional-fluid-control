module
public import SingleControl.InjectCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Quantitative invertibility under mean subtraction -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter Matrix SingleControl.Ages
open scoped Topology
set_option maxHeartbeats 300000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {n : ℕ} {w g h P : Fin (n+1) → X → ℝ} {A R B W M δ : ℝ}


def before (μ : Measure X) (A δ : ℝ) (g : Fin (n+1) → X → ℝ) (v : Fin (n+1) → ℝ)
    (i : Fin (n+1)) :=
  if i = 0 then v 0 else v i/δ + rowMean μ A (g i) * v 0

theorem before_bound (hw : Centered μ A w) (hg : Tests g R) (hr : 0 ≤ R)
    (hd : 0 < δ) (v : Fin (n+1) → ℝ) :
    ‖before μ A δ g v‖ ≤ (1 + 1/δ + R)*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  unfold before
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    exact (norm_le_pi_norm v _).trans (le_mul_of_one_le_left (norm_nonneg _)
      (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right hr)))
  rw [ite_eq_right hi]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,Real.norm_of_nonneg hd.le,norm_mul,Real.norm_eq_abs (rowMean _ _ _)]
  refine (add_le_add (div_le_div_of_nonneg_right (norm_le_pi_norm v i) hd.le)
    (mul_le_mul (hg.mean_bound hw _) (norm_le_pi_norm v 0) (norm_nonneg _) hr)).trans ?_
  rw [add_mul,add_mul,one_mul,one_div,inv_mul_eq_div]
  gcongr
  exact le_add_of_nonneg_left (norm_nonneg _)

omit [IsFiniteMeasure μ] in
theorem row_action (hg : Tests g R) (hp : ∀ j, Integrable (P j) μ)
    (A δ : ℝ) (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (pairing μ (centeredRows μ A δ g) P *ᵥ v) i =
      if i = 0 then (pairing μ g P *ᵥ v) 0
      else δ*((pairing μ g P *ᵥ v) i - rowMean μ A (g i)*(pairing μ g P *ᵥ v) 0) := by
  by_cases hi : i = 0
  · simp [hi,pairing,mulVec,dotProduct,centeredRows,hg.one]
  rw [ite_eq_right hi]
  have he (j) : pairing μ (centeredRows μ A δ g) P i j =
      δ*(pairing μ g P i j - rowMean μ A (g i)*pairing μ g P 0 j) := by
    simp only [pairing,of_apply,centeredRows,ite_eq_right hi,mul_assoc,sub_mul,hg.one,one_mul]
    rw [integral_const_mul,integral_sub (hg.product (hp j) i) ((hp j).const_mul _),
      integral_const_mul]
  simp only [mulVec,dotProduct,he,mul_assoc,sub_mul,Finset.mul_sum]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]

omit [IsFiniteMeasure μ] in
theorem before_action (hg : Tests g R) (hp : ∀ j, Integrable (P j) μ)
    (A : ℝ) (hd : 0 < δ) (v b : Fin (n+1) → ℝ) :
    pairing μ (centeredRows μ A δ g) P *ᵥ v = b ↔
      pairing μ g P *ᵥ v = before μ A δ g b := by
  have h₀ := row_action hg hp A δ v 0
  simp only [ite_true] at h₀
  constructor
  · intro he
    have hh := h₀.symm.trans (congrFun he 0)
    ext i
    by_cases hi : i = 0
    · simpa [hi,before] using hh
    have h := (row_action hg hp A δ v i).symm.trans (congrFun he i)
    rw [ite_eq_right hi,hh] at h
    rw [before,ite_eq_right hi,← h]
    field_simp
    ring
  · intro he
    ext i
    rw [row_action hg hp,he]
    by_cases hi : i = 0
    · simp [hi,before]
    simp [hi,before]
    exact mul_div_cancel₀ _ hd.ne'

theorem mulVec_inj {T : Mat (n+1)} : Function.Injective T.mulVec ↔ T.det ≠ 0 := by
  rw [mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

omit [IsFiniteMeasure μ] in
theorem centered_det (hg : Tests g R) (hp : ∀ j, Integrable (P j) μ)
    (A : ℝ) (hd : 0 < δ) (hinv : (pairing μ g P).det ≠ 0) :
    (pairing μ (centeredRows μ A δ g) P).det ≠ 0 := by
  refine mulVec_inj.mp (fun v b he => mulVec_inj.mpr hinv ?_)
  exact ((before_action hg hp A hd v _).mp he).trans
    ((before_action hg hp A hd b _).mp rfl).symm

theorem coefficient_bound (hw : Centered μ A w) (hg : Tests g R) (hp : ∀ j, Integrable (P j) μ)
    (hr : 0 ≤ R) (hd : 0 < δ) (hinv : (pairing μ g P).det ≠ 0) (hB : 0 ≤ B)
    (hc : ∀ b, ‖coefficients (pairing μ g P) (A • b)‖ ≤ B * ‖b‖) (v : Fin (n+1) → ℝ) :
    ‖coefficients (pairing μ (centeredRows μ A δ g) P) (A • v)‖ ≤
      (B*(1 + 1/δ + R))*‖v‖ := by
  let b := before μ A δ g v
  have ht : before μ A δ g (A • v) = A • b := by
    ext i
    by_cases hi : i = 0 <;> simp [before,b,hi]
    ring
  have he := (before_action hg hp A hd _ _).mp (solve (centered_det hg hp A hd hinv) (A • v))
  rw [ht] at he
  rw [mulVec_inj.mpr hinv (he.trans (solve hinv _).symm),mul_assoc]
  exact (hc _).trans (mul_le_mul_of_nonneg_left (before_bound hw hg hr hd _) hB)

end SingleControl.Injection
