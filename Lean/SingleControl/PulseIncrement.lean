module

public import SingleControl.PulseVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulative variation from a balance with jumps

These rules treat a coefficient as a sum of an initial value, integrated
rates and right-continuous jumps. Endpoint charges are counted only once.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory

namespace Variation

variable {T V W : ℝ} {u v : ℝ → ℝ}

theorem congr (hu : Variation T V u) (he : EqOn u v (Icc 0 T)) : Variation T V v := by
  obtain ⟨g,hg,hg'⟩ := hu
  refine ⟨g,?_,hg'⟩
  intro x y hx hxy hy
  rw [← he (show y ∈ Icc 0 T from ⟨hx.trans hxy,hy⟩),
    ← he (show x ∈ Icc 0 T from ⟨hx,hxy.trans hy⟩)]
  exact hg _ _ hx hxy hy

theorem enlarge (hu : Variation T V u) (hle : V ≤ W) : Variation T W u := by
  obtain ⟨g,hg,hg'⟩ := hu
  exact ⟨g,hg,hg'.trans hle⟩

theorem constant (T c : ℝ) : Variation T 0 (fun _ => c) :=
  ⟨fun _ => 0,fun _ _ _ _ _ => by simp,by simp⟩

theorem add (hu : Variation T V u) (hv : Variation T W v) :
    Variation T (V+W) (fun t => u t + v t) := by
  obtain ⟨g,hg,hg'⟩ := hu
  obtain ⟨f,hf,hf'⟩ := hv
  refine ⟨fun t => g t + f t,?_,by linarith⟩
  intro x y hx hxy hy
  rw [add_sub_add_comm,add_sub_add_comm (g y)]
  exact (abs_add_le _ _).trans (add_le_add (hg _ _ hx hxy hy) (hf _ _ hx hxy hy))

theorem sum {ι : Type*} [Fintype ι] {V : ι → ℝ} {F : ι → ℝ → ℝ}
    (hf : ∀ i, Variation T (V i) (F i)) :
    Variation T (∑ i, V i) (fun t => ∑ i, F i t) := by
  choose G hg hg' using hf
  refine ⟨fun t => ∑ i, G i t,?_,?_⟩
  · intro x y hx hxy hy
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hg i _ _ hx hxy hy)
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => hg' i

theorem jump (T a c : ℝ) : Variation T |c| (fun t => if a ≤ t then c else 0) := by
  refine ⟨fun t => if a ≤ t then |c| else 0,?_,?_⟩
  · intro x y _ hxy _
    by_cases h : a ≤ x
    · simp [h,h.trans hxy]
    · by_cases h' : a ≤ y <;> simp [h,h']
  · dsimp only
    split_ifs <;> linarith [abs_nonneg c]

theorem rate (hi : IntegrableOn u (Icc 0 T)) :
    Variation T (∫ t in Icc 0 T, ‖u t‖) (fun t => ∫ x in Ioc 0 t, u x) := by
  refine ⟨fun t => ∫ x in Ioc 0 t, ‖u x‖,?_,by simp [integral_Icc_eq_integral_Ioc]⟩
  intro x y hx hxy hy
  have h₁ : IntervalIntegrable u volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (hi.mono_set (Icc_subset_Icc le_rfl (hxy.trans hy)))
  have h₂ : IntervalIntegrable u volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (hi.mono_set (Icc_subset_Icc hx hy))
  simp only [← intervalIntegral.integral_of_le hx,← intervalIntegral.integral_of_le (hx.trans hxy)]
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    ← intervalIntegral.integral_add_adjacent_intervals h₁.norm h₂.norm,
    add_sub_cancel_left,add_sub_cancel_left,intervalIntegral.integral_of_le hxy,
    intervalIntegral.integral_of_le hxy,← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

end Variation
end SingleControl.Pulse.Cartesian
