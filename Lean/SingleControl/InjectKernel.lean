module
public import SingleControl.InjectRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A bounded positive averaging kernel with an exact selector -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter Matrix SingleControl.Ages
open scoped Topology
set_option maxHeartbeats 300000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {n : ℕ} {w g h P : Fin (n+1) → X → ℝ} {A R B W M δ : ℝ}


structure Selector (μ : Measure X) (A B : ℝ) (w h P : Fin (n+1) → X → ℝ) : Prop where
  centered : Centered μ A h
  bounded : ∃ M : ℝ, Tests h M
  kernel : Grid.Kernel μ (Ages.kernel A w h)
  positive : ∀ x y, 0 ≤ Ages.kernel A w h x y
  product : ∀ i j, Integrable (fun x => h i x * P j x) μ
  det : (pairing μ h P).det ≠ 0
  bound : ∀ v, ‖coefficients (pairing μ h P) (A • v)‖ ≤ B * ‖v‖

theorem kernel_scale (n : ℕ) (hw : 0 ≤ W) (hr : 0 ≤ R) :
    ∃ δ > 0, (n:ℝ)*(W * (δ*(2*R))) ≤ 1 := by
  refine ⟨(1+n*W*(2*R))⁻¹,by positivity,?_⟩
  have h : (0:ℝ) < 1+n*W*(2*R) := by positivity
  calc
    _ = (n*W*(2*R))/(1+n*W*(2*R)) := by ring
    _ ≤ 1 := (div_le_one h).mpr (le_add_of_nonneg_left zero_le_one)

omit [IsFiniteMeasure μ] in
theorem grid_kernel (hw : Centered μ A w) (hh : Centered μ A h)
    (ht : Tests w W) (hu : Tests h M)
    (hp : ∀ x y, 0 ≤ kernel A w h x y) : Grid.Kernel μ (kernel A w h) := by
  refine ⟨?_,Eventually.of_forall fun _ => hp _ _,?_,
    Eventually.of_forall (marginal hw hh),Eventually.of_forall (marginal' hw hh)⟩
  · unfold Function.uncurry kernel
    exact measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
      ((ht.meas i).comp measurable_fst).mul ((hu.meas i).comp measurable_snd)))
  · refine ⟨A⁻¹ * ∑ _ : Fin (n+1), W*M,Eventually.of_forall (fun p => ?_)⟩
    rw [kernel,abs_mul,abs_of_pos (inv_pos.mpr hw.positive)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hw.positive.le)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul (ht.bound i _) (hu.bound i _) (abs_nonneg _)
      ((abs_nonneg _).trans (ht.bound i p.1))

theorem make_selector (hw : Centered μ A w) (ht : Tests w W) (hg : Tests g R)
    (hp : ∀ j, Integrable (P j) μ) (hr : 0 ≤ R) (hd : 0 < δ)
    (hs : (n:ℝ)*(W * (δ*(2*R))) ≤ 1)
    (hinv : (pairing μ g P).det ≠ 0) (hB : 0 ≤ B)
    (hc : ∀ v, ‖coefficients (pairing μ g P) (A • v)‖ ≤ B * ‖v‖) :
    Selector μ A (B*(1 + 1/δ + R)) w (centeredRows μ A δ g) P := by
  have hh := zero_mean hw hg δ
  have hu := tests_centered hw hg hd
  have hn := nonnegative hw hh (fun _ => ht.bound _)
    (fun i => center_bound hw hg hd (Fin.succ_ne_zero i)) hs
  exact ⟨hh,⟨_,hu⟩,grid_kernel hw hh ht hu hn,hn,fun i j => hu.product (hp j) i,
    centered_det hg hp A hd hinv,coefficient_bound hw hg hp hr hd hinv hB hc⟩

omit [IsFiniteMeasure μ] in
theorem Selector.recover (s : Selector μ A B w h P) (v : Fin (n+1) → ℝ) :
    average μ A w h (combine P (coefficients (pairing μ h P) (A • v))) = combine w v :=
  Ages.recover s.centered.positive s.product s.det v

end SingleControl.Injection
