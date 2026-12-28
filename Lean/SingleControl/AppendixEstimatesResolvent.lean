module
public import SingleControl.AppendixEstimatesContinuous
public import PDE.Analysis.Variational.LaxMilgram

/-! Symmetric regularization in a Hilbert triple. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (T : GelfandTriple (V := X) (H := Y))
local notation "D" => StrongDual ℝ X
open PDE.Analysis.Variational

def weight (n : ℕ) : ℝ := 1 / (n+1 : ℝ)

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

def form (n : ℕ) : X →L[ℝ] X →L[ℝ] ℝ :=
  T.energyToDual + weight n • (GelfandTriple.identity X).energyToDual

theorem form_apply (n : ℕ) (x y : X) :
    form T n x y = ⟪T.inclusion x,T.inclusion y⟫_ℝ + weight n * ⟪x,y⟫_ℝ := rfl

theorem form_coercive (n : ℕ) : IsCoercive (form T n) := by
  refine ⟨weight n,weight_pos n,fun v => ?_⟩
  rw [form_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    pow_two ‖v‖,mul_assoc]
  exact le_add_of_nonneg_left (sq_nonneg _)

variable [CompleteSpace X]

def smooth (n : ℕ) : D →L[ℝ] X := solveCLM _ (form_coercive T n)

def regular (n : ℕ) : X →L[ℝ] X := (smooth T n).comp T.energyToDual

theorem smooth_eq (n : ℕ) (g : D) (v : X) :
    ⟪T.inclusion (smooth T n g),T.inclusion v⟫_ℝ +
      weight n * ⟪smooth T n g,v⟫_ℝ = g v :=
  solve.isWeakSolution _ (form_coercive T n) g v

theorem symmetric (n : ℕ) (g h : D) : g (smooth T n h) = h (smooth T n g) := by
  rw [← smooth_eq T n g (smooth T n h),← smooth_eq T n h (smooth T n g),
    real_inner_comm (T.inclusion (smooth T n g)),real_inner_comm (smooth T n g)]

theorem regular_eq (n : ℕ) (x v : X) :
    ⟪T.inclusion (regular T n x),T.inclusion v⟫_ℝ +
      weight n * ⟪regular T n x,v⟫_ℝ = ⟪T.inclusion x,T.inclusion v⟫_ℝ :=
  smooth_eq T n (T.energyToDual x) v

theorem regular_contract (n : ℕ) (x : X) : ‖regular T n x‖ ≤ ‖x‖ := by
  let y := regular T n x
  have h : ⟪T.inclusion y,T.inclusion (y-x)⟫_ℝ + weight n * ⟪y,y-x⟫_ℝ =
      ⟪T.inclusion x,T.inclusion (y-x)⟫_ℝ := regular_eq T n x _
  have hn : weight n * ⟪y,y-x⟫_ℝ = -‖T.inclusion (y-x)‖^2 := by
    rw [← real_inner_self_eq_norm_sq,map_sub T.inclusion,inner_sub_left]
    rw [map_sub T.inclusion] at h
    linarith
  have hy := nonpos_of_mul_nonpos_right (hn.le.trans (neg_nonpos.mpr (sq_nonneg _)))
    (weight_pos n)
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hy
  have he : ‖y‖^2 ≤ ‖y‖*‖x‖ := (sub_nonpos.mp hy).trans (real_inner_le_norm _ _)
  by_cases hz : ‖y‖ = 0
  · exact hz.le.trans (norm_nonneg _)
  rw [pow_two] at he
  exact (mul_le_mul_iff_right₀ ((norm_nonneg y).lt_of_ne (Ne.symm hz))).mp he

end SingleControl.AppendixEstimates
