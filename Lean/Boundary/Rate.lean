module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-!
# Regularity of the averaged inlet flux

Integrating the smooth density over the fixed label interval preserves
continuity and the Lipschitz estimate on a bounded time interval.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary

open Set MeasureTheory

/-- Regularity of the left-endpoint source in the cell quadrature. -/
theorem integrated_rate {S : ℝ} {U : ℝ × ℝ → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) U) :
    Continuous (fun t => ∫ y in Ioo (1:ℝ) 2, U (t,y)) ∧
    ∃ H : ℝ, ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S,
      |(∫ u in Ioo (1:ℝ) 2, U (x,u)) - (∫ u in Ioo (1:ℝ) 2, U (y,u))| ≤ H * |x-y| := by
  simp_rw [← integral_Icc_eq_integral_Ioo]
  constructor
  · exact continuous_parametric_integral_of_continuous
      (f := fun t y => U (t,y)) h.continuous isCompact_Icc
  obtain ⟨K,hK⟩ := (h.contDiffOn (s := Icc 0 S ×ˢ Icc (1:ℝ) 2)).exists_lipschitzOnWith
    (by simp) ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨K, fun x hx y hy => ?_⟩
  have hi (t : ℝ) : IntegrableOn (fun u => U (t,u)) (Icc (1:ℝ) 2) :=
    (h.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc
  rw [← integral_sub (hi x) (hi y), ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := (K:ℝ)*|x-y|)
    isCompact_Icc.measure_lt_top ?_).trans_eq ?_
  · intro u hu
    have hk := hK.dist_le_mul (x := (x,u)) ⟨hx,hu⟩ (y := (y,u)) ⟨hy,hu⟩
    simpa only [Prod.dist_eq, dist_self, max_eq_left (abs_nonneg (x-y)), Real.dist_eq,
      Real.norm_eq_abs] using hk
  · rw [Real.volume_real_Icc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    norm_num

end LocalizedBoundary
