module
public import SingleControl.InjectRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Polynomial probes with a fixed smooth cutoff -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter Matrix SingleControl.Ages
open scoped Topology
set_option maxHeartbeats 300000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {n : ℕ} {w g h P : Fin (n+1) → X → ℝ} {A R B W M δ : ℝ}


def chi (R y : ℝ) := Ages.window 0 0 (y/(2*R))

theorem chi_small (hr : 0 < R) {y : ℝ} (hy : |y| ≤ R) : chi R y = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  change dist (y/(2*R)) 0 ≤ Ages.width 0 / 2
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < 2*R)]
  refine (div_le_iff₀ (by positivity : 0 < 2*R)).mpr ?_
  simpa [Ages.width] using hy

theorem chi_large (hr : 0 < R) {y : ℝ} (hy : 2*R ≤ |y|) : chi R y = 0 := by
  apply ContDiffBump.zero_of_le_dist
  change Ages.width 0 ≤ dist (y/(2*R)) 0
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < 2*R)]
  refine (le_div_iff₀ (by positivity : 0 < 2*R)).mpr ?_
  simpa [Ages.width] using hy

def raw (n : ℕ) (y : X → ℝ) (i : Fin (n+1)) (x : X) := y x ^ (2*i.val)
def trim (n : ℕ) (R : ℝ) (y : X → ℝ) (i : Fin (n+1)) (x : X) :=
  if i = 0 then 1 else chi R (y x)*raw n y i x

theorem chi_bound (R y : ℝ) : 0 ≤ chi R y ∧ chi R y ≤ 1 :=
  ⟨(Ages.window 0 0).nonneg,(Ages.window 0 0).le_one⟩

theorem trim_tests (n : ℕ) (hr : 1 ≤ R) {y : X → ℝ} (hy : Measurable y) :
    Tests (trim n R y) ((2*R)^(2*n)) := by
  refine ⟨by simp [trim],?_,?_⟩
  · intro i
    unfold trim
    by_cases hi : i = 0
    · simp only [hi,ite_true]
      exact measurable_const
    simp only [hi,ite_false]
    exact ((Ages.window 0 0).continuous.measurable.comp (hy.div_const _)).mul (hy.pow_const _)
  · intro i x
    have hh : 1 ≤ 2*R := by linarith
    by_cases hi : i = 0
    · rw [trim,ite_eq_left hi,abs_one]
      exact one_le_pow₀ hh
    rw [trim,ite_eq_right hi,abs_mul,abs_of_nonneg (chi_bound _ _).1,raw,abs_pow]
    rcases le_total |y x| (2*R) with he|he
    · exact (mul_le_of_le_one_left (by positivity) (chi_bound _ _).2).trans
        ((pow_le_pow_left₀ (abs_nonneg _) he _).trans
          (pow_le_pow_right₀ hh (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp i.isLt))))
    · rw [chi_large (zero_lt_one.trans_le hr) he,zero_mul]
      exact pow_nonneg (zero_le_one.trans hh) _

end SingleControl.Injection
