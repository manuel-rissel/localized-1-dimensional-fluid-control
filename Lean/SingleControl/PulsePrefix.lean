module

public import SingleControl.PulseAuxiliaryLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Drift cancellation up to any fixed time

Stopping the test at an arbitrary time costs at most one extra jump
of a bounded velocity coefficient. This handles a cut through a pulse.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {T B V τ : ℝ} {u : ℝ → ℝ}

def cut {E : Type*} [Zero E] (τ : ℝ) (U : ℝ → E) : ℝ → E := (Iic τ).indicator U

theorem Variation.cutoff (hu : Variation T V u)
    (hT : 0 ≤ T) (hτ : 0 ≤ τ) (hb : ∀ t ∈ Icc 0 T, |u t| ≤ B) :
    Variation T (V+B) (cut τ u) := by
  obtain ⟨g,hg,hg'⟩ := hu
  refine ⟨fun t => g t + if τ < t then B else 0,?_,?_⟩
  · intro x y hx hxy hy
    have hh := (abs_nonneg _).trans (hg x y hx hxy hy)
    have hs : |u x| ≤ B := hb x ⟨hx,hxy.trans hy⟩
    by_cases h : τ < x
    · simp [cut,Iic,indicator,h.not_ge,(h.trans_le hxy).not_ge,h,h.trans_le hxy]
      linarith
    · by_cases h' : τ < y
      · simp [cut,indicator,h,h',le_of_not_gt h,h'.not_ge]
        linarith
      · simp [cut,indicator,h,h',le_of_not_gt h,le_of_not_gt h']
        linarith [hg _ _ hx hxy hy]
  · have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0 ⟨le_rfl,hT⟩)
    dsimp only
    split_ifs <;> linarith

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {h Δ C : ℝ} {dom : Domain (interior A) Γ} {Z : ℝ → Scalar (interior A)}

lemma cut_norm {E : Type*} [NormedAddCommGroup E] {U : ℝ → E} {t : ℝ} :
    ‖cut τ U t‖ ≤ ‖U t‖ := by
  by_cases h : t ≤ τ
  · simp [cut,h]
  · simp [cut,h]

theorem Auxiliary.cut_data (q : Auxiliary dom T Δ h C p Z) (hT : 0 ≤ T) (τ : ℝ) :
    DriftData T Δ (C*(2*C)) 1 p (fun _ => 1) (cut τ Z) q.S := by
  apply q.weights.drift_data hT q.packed continuous_const (by simp)
    (q.measurable.indicator measurableSet_Iic)
  intro i
  filter_upwards [q.samples i] with t ht
  exact cut_norm.trans ht

theorem Auxiliary.drift_prefix {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {p : ∀ n, I n → Slot} {h : ℕ → ℝ} {Z : ℕ → ℝ → Scalar (interior A)}
    (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n))
    (hT : 0 ≤ T) (hh : Tendsto h atTop (𝓝 0)) (hτ : 0 ≤ τ)
    (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (ξ : Scalar (interior A)) :
    Tendsto (fun n => drift T (p n) (fun _ => 1) (cut τ (Z n)) ξ) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => C*h n) atTop (𝓝 0) := by simpa using hh.const_mul C
  have hC := (q 0).weights.factor
  refine drift_limit_dual (M := C) (L := 0) dom
    (Eventually.of_forall (fun n => (q n).cut_data hT τ)) hb (Eventually.of_forall (fun n =>
      ⟨mul_nonneg (q n).weights.factor (q n).weights.step.le,(q n).weights.mass⟩))
    (by simp) ?_ ?_ ξ
  · filter_upwards with n
    intro t ht
    by_cases h : t ≤ τ
    · simpa [cut,h] using hs n t ht
    · simpa [cut,h] using hC
  · intro w
    refine ⟨variationCost dom C w + C*‖recover dom w‖,?_⟩
    filter_upwards with n
    refine (((q n).variation w).cutoff hT hτ ?_).congr ?_
    · intro t ht
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hs n t ht) (norm_nonneg _))
    · intro t _
      by_cases h : t ≤ τ <;> simp [cut,h]

end SingleControl.Pulse.Cartesian
