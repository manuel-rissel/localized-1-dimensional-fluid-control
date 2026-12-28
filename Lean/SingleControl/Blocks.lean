module
public import SingleControl.Discrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Testing the coarse transition matrix -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Finset

variable {X I : Type} [MeasurableSpace X] {μ : Measure X} [Fintype I]
    {a b : X → Option I} {h g : X → ℝ} {u w : I → ℝ} {v M δ : ℝ}

def block (a b : X → Option I) (u w : I → ℝ) (x : X) :=
  ∑ i, ∑ j, (transition a b i j).indicator (fun _ => u i * w j) x

def sample (A : I → I → ℝ) (u w : I → ℝ) :=
  ∑ i, ∑ j, A i j * (u i * w j)

structure Test (a : X → Option I) (h : X → ℝ) (u : I → ℝ) (M δ : ℝ) : Prop where
  meas : Measurable h
  bound : ∀ x, |h x| ≤ M
  val : ∀ i, |u i| ≤ M
  osc : ∀ x i, a x = some i → |h x - u i| ≤ δ

omit [Fintype I] in
theorem Test.comp {Y : Type} [MeasurableSpace Y] (ht : Test a h u M δ)
    {f : Y → X} (hf : Measurable f) : Test (a ∘ f) (h ∘ f) u M δ :=
  ⟨ht.meas.comp hf,fun y => ht.bound (f y),ht.val,fun y => ht.osc (f y)⟩

theorem block_error (hh : Test a h u M δ) (hg : Test b g w M δ) (hm : 0 ≤ M)
    (hd : 0 ≤ δ) (x : X) :
    |h x * g x - block a b u w x| ≤ 2*M*δ + (hole a).indicator (fun _ => M^2) x +
      (hole b).indicator (fun _ => M^2) x := by
  classical
  have hbd : |h x * g x| ≤ M^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (hh.bound x) (hg.bound x) (abs_nonneg _) hm
  rw [abs_mul] at hbd
  have hp : 0 ≤ 2*M*δ := by positivity
  have hz := sq_nonneg M
  cases ha : a x <;> cases hb : b x
  · simp [block,indicator,transition,hole,ha,hb]
    linarith
  · simp [block,indicator,transition,hole,ha,hb]
    linarith
  · simp [block,indicator,transition,hole,ha,hb]
    linarith
  · rename_i i j
    have he : block a b u w x = u i * w j := by
      simp [block,indicator,transition,ha,hb,ite_and]
    rw [he,show h x * g x - u i * w j =
      (h x - u i) * g x + u i * (g x - w j) by ring]
    simp only [indicator_of_notMem (show x ∉ hole a by simp [hole,ha]),
      indicator_of_notMem (show x ∉ hole b by simp [hole,hb]),add_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul (hh.osc x i ha) (hg.bound x) (abs_nonneg _) hd
    have h₂ := mul_le_mul (hh.val i) (hg.osc x j hb) (abs_nonneg _) hm
    linarith

variable [IsFiniteMeasure μ]

theorem block_integral (ha : EqualCells μ v a) (hb : EqualCells μ v b) (u w : I → ℝ) :
    Integrable (block a b u w) μ ∧
    (∫ x, block a b u w x ∂μ) = sample (mass μ a b) u w := by
  have hm (i j) : MeasurableSet (transition a b i j) := (ha.meas i).inter (hb.meas j)
  have ht (i j) := (integrable_const (μ := μ) (u i * w j)).indicator (hm i j)
  have hr (i) := integrable_finsetSum univ (fun j _ => ht i j)
  refine ⟨integrable_finsetSum univ (fun i _ => hr i),?_⟩
  unfold block sample mass
  rw [integral_finsetSum _ (fun i _ => hr i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => ht i j)]
  exact sum_congr rfl fun j _ => integral_indicator_const _ (hm i j)

end SingleControl.Grid
