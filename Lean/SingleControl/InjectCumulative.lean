module
public import SingleControl.InjectCutoff
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The normalized cumulative matrix of separated packets -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter Matrix SingleControl.Ages
open scoped Topology
set_option maxHeartbeats 300000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {n : ℕ} {w g h P : Fin (n+1) → X → ℝ} {A R B W M δ : ℝ}


def cumulative (n : ℕ) : Mat (n+1) :=
  Matrix.of (fun i j => if i ≤ j then 1 else 0)

theorem cumulative_det (n : ℕ) : (cumulative n).det ≠ 0 := by
  have h : (cumulative n).IsUpperTriangular := by
    intro i j hij
    exact ite_eq_right (not_le.mpr hij)
  rw [det_of_isUpperTriangular h]
  simp [cumulative]

variable {L ε : ℝ} {m : Fin (n+1) → ℝ}

def normalized (T : Mat (n+1)) (m : Fin (n+1) → ℝ) :=
  T * Matrix.diagonal (fun j => (m j)⁻¹)

theorem cumulative_bound {T : Mat (n+1)} (hl : 0 < L)
    (hm : ∀ j, L ≤ m j) (he : 0 < ε)
    (h : ∀ i j, |T i j - (if i ≤ j then m j else 0)| ≤ ε*L) (i j) :
    |normalized T m i j - cumulative n i j| ≤ ε := by
  have hp := hl.trans_le (hm j)
  rw [normalized,mul_diagonal,cumulative,of_apply,← div_eq_mul_inv]
  have hh := (h i j).trans (mul_le_mul_of_nonneg_left (hm j) he.le)
  by_cases hij : i ≤ j
  · rw [ite_eq_left hij] at hh ⊢
    rw [div_sub_one hp.ne',abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr hh
  · rw [ite_eq_right hij] at hh ⊢
    rw [sub_zero,abs_div,abs_of_pos hp]
    rw [sub_zero] at hh
    exact (div_le_iff₀ hp).mpr hh

theorem unscale {T : Mat (n+1)} (hl : 0 < L) (hm : ∀ j, L ≤ m j) (A B : ℝ)
    (h : (normalized T m).det ≠ 0)
    (hb : ∀ v, ‖coefficients (normalized T m) (A • v)‖ ≤ B*‖v‖) :
    T.det ≠ 0 ∧ ∀ v, ‖coefficients T (A • v)‖ ≤ B/L*‖v‖ := by
  have ht : T.det ≠ 0 := by
    rw [normalized,det_mul] at h
    exact left_ne_zero_of_mul h
  refine ⟨ht,?_⟩
  intro v
  let c := coefficients (normalized T m) (A • v)
  have he : coefficients T (A • v) = Matrix.diagonal (fun j => (m j)⁻¹) *ᵥ c := by
    apply mulVec_inj.mpr ht
    rw [solve ht,mulVec_mulVec]
    exact (solve h _).symm
  have hx : ‖c‖ ≤ B * ‖v‖ := hb v
  rw [he,div_mul_eq_mul_div]
  apply (pi_norm_le_iff_of_nonneg (div_nonneg ((norm_nonneg _).trans hx) hl.le)).mpr
  intro j
  have hp := hl.trans_le (hm j)
  rw [mulVec_diagonal,inv_mul_eq_div,norm_div,Real.norm_of_nonneg hp.le]
  exact div_le_div₀ ((norm_nonneg _).trans hx)
    ((norm_le_pi_norm c j).trans hx) hl (hm j)

theorem stable_cumulative (n : ℕ) (A : ℝ) (hl : 0 < L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ ε > 0, ∀ T : Mat (n+1), ∀ m : Fin (n+1) → ℝ, (∀ j, L ≤ m j) →
      (∀ i j, |T i j - (if i ≤ j then m j else 0)| ≤ ε) →
      T.det ≠ 0 ∧ ∀ v, ‖coefficients T (A • v)‖ ≤ B*‖v‖ := by
  obtain ⟨C,hC,ε,he,h⟩ := entry_stability (cumulative_det n) A
  refine ⟨C/L,by positivity,ε*L,by positivity,?_⟩
  intro T m hm ht
  obtain ⟨hi,hb⟩ := h _ (cumulative_bound hl hm he ht)
  exact unscale hl hm A C hi hb

end SingleControl.Injection
