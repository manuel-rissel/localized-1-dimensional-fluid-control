module
public import SingleControl.Bumps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Pairings with one finite-rank averaging kernel

Index zero is the constant function in each family. All other indices
have mean zero. No probability normalization of area is assumed.
-/
@[expose] public noncomputable section
namespace SingleControl.Ages
open MeasureTheory Set Matrix

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} {A : ℝ} {w h : Fin (n+1) → X → ℝ}

structure Centered (μ : Measure X) (A : ℝ) (w : Fin (n+1) → X → ℝ) : Prop where
  positive : 0 < A
  unit : ∀ x, w 0 x = 1
  integrable : ∀ i, Integrable (w i) μ
  mean : ∀ i, (∫ x, w i x ∂μ) = if i = 0 then A else 0

def kernel (A : ℝ) (w h : Fin (n+1) → X → ℝ) (x y : X) : ℝ :=
  A⁻¹ * ∑ i, w i x * h i y

theorem marginal (hw : Centered μ A w) (hh : Centered μ A h) (x : X) :
    (∫ y, kernel A w h x y ∂μ) = 1 := by
  unfold kernel
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hh.integrable i).const_mul _)]
  simp [integral_const_mul,hh.mean,hw.unit,hw.positive.ne']

theorem marginal' (hw : Centered μ A w) (hh : Centered μ A h) (y : X) :
    (∫ x, kernel A w h x y ∂μ) = 1 := by
  have he (x : X) : kernel A w h x y = kernel A h w y x := by
    unfold kernel
    simp only [mul_comm (w _ x)]
  simp_rw [he]
  exact marginal hh hw y

theorem nonnegative (hw : Centered μ A w) (hh : Centered μ A h) {W H : ℝ}
    (hW : ∀ i : Fin n, ∀ x, |w i.succ x| ≤ W)
    (hH : ∀ i : Fin n, ∀ x, |h i.succ x| ≤ H)
    (hsmall : n * (W * H) ≤ 1) (x y : X) : 0 ≤ kernel A w h x y := by
  refine mul_nonneg (inv_nonneg.mpr hw.positive.le) ?_
  rw [Fin.sum_univ_succ,hw.unit,hh.unit,one_mul]
  have hSum : |∑ i : Fin n, w i.succ x * h i.succ y| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (f := fun i : Fin n => |w i.succ x * h i.succ y|)
      (g := fun _ => W*H) ?_).trans (by simpa using hsmall)
    intro i _
    rw [abs_mul]
    exact mul_le_mul (hW i x) (hH i y) (abs_nonneg _) ((abs_nonneg _).trans (hW i x))
  linarith [(abs_le.mp hSum).1]

def pairing (μ : Measure X) (h P : Fin (n+1) → X → ℝ) : Mat (n+1) :=
  of fun k j => ∫ y, h k y * P j y ∂μ

def combine (P : Fin (n+1) → X → ℝ) (c : Fin (n+1) → ℝ) (x : X) :=
  ∑ j, c j * P j x

def average (μ : Measure X) (A : ℝ) (w h : Fin (n+1) → X → ℝ) (f : X → ℝ) (x : X) :=
  ∫ y, kernel A w h x y * f y ∂μ

variable {P : Fin (n+1) → X → ℝ} {f : X → ℝ}

theorem average_eq (hf : ∀ i, Integrable (fun y => h i y * f y) μ) (x : X) :
    average μ A w h f x = A⁻¹ * ∑ i, w i x * ∫ y, h i y * f y ∂μ := by
  simp only [average,kernel,mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hf i).const_mul _)]
  simp only [integral_const_mul]

theorem pair_combine (hi : ∀ i j, Integrable (fun y => h i y * P j y) μ)
    (c : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    Integrable (fun y => h i y * combine P c y) μ ∧
    (∫ y, h i y * combine P c y ∂μ) = (pairing μ h P *ᵥ c) i := by
  have he (y) : h i y * combine P c y = ∑ j, h i y * P j y * c j := by
    simp only [combine, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun j _ => (hi i j).mul_const _,?_⟩
  rw [integral_finsetSum _ (fun j _ => (hi i j).mul_const _)]
  simp only [integral_mul_const, pairing,mulVec,dotProduct, of_apply]

/-- One linear choice of coefficients recovers every target in the
chosen basis. The nonzero determinant is a property of the actual
pairings after all cutoffs, shifts and rescalings. -/
theorem recover (ha : 0 < A)
    (hi : ∀ i j, Integrable (fun y => h i y * P j y) μ)
    (hinv : (pairing μ h P).det ≠ 0) (b : Fin (n+1) → ℝ) :
    average μ A w h (combine P (coefficients (pairing μ h P) (A • b))) = combine w b := by
  let c := coefficients (pairing μ h P) (A • b)
  funext x
  rw [average_eq (fun i => (pair_combine hi c i).1)]
  have he (i) : (∫ y, h i y * combine P c y ∂μ) = A * b i := by
    rw [(pair_combine hi c i).2]
    exact congrFun (solve hinv (A • b)) i
  change A⁻¹ * ∑ i, w i x * ∫ y, h i y * combine P c y ∂μ = _
  simp_rw [he]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = A⁻¹ * A * (b i * w i x) := by ring
    _ = _ := by rw [inv_mul_cancel₀ ha.ne',one_mul]

end SingleControl.Ages
