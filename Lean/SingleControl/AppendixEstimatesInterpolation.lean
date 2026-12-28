module
public import SingleControl.AppendixEstimatesSamples

/-! Hilbert triple interpolation in time. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (T : GelfandTriple (V := X) (H := Y))
local notation "μ" => volume.restrict (Icc a b)

theorem holder {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (u : Lp E 2 μ) (v : Lp F 2 μ) :
    (∫ t in Icc a b, ‖u t‖ * ‖v t‖) ≤ ‖u‖ * ‖v‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq («μ» := μ) Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp u).norm)
    (by simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp v).norm)
  have he (r : ℝ) (hr : 0 ≤ r) : (r^2) ^ ((2:ℝ)⁻¹) = r := by
    rw [← one_div,← Real.sqrt_eq_rpow,Real.sqrt_sq hr]
  simpa only [Real.norm_eq_abs,abs_norm,Real.rpow_two,one_div,
    ← Lp.norm_sq_eq_integral_norm_sq,he _ (norm_nonneg _)] using h

theorem interpolation (u : Lp X 2 μ) :
    ‖T.inclusion.compLp u‖^2 ≤ ‖u‖ * ‖T.energyToDual.compLp u‖ := by
  let v := T.energyToDual.compLp u
  let y := T.inclusion.compLp u
  rw [Lp.norm_sq_eq_integral_norm_sq]
  refine le_trans ?_ (holder u v)
  refine integral_mono_ae ((Lp.memLp y).integrable_norm_pow (by norm_num))
    ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm) ?_
  filter_upwards [T.inclusion.coeFn_compLp u,T.energyToDual.coeFn_compLp u] with t ht hu
  change ‖(T.inclusion.compLp u) t‖^2 ≤ ‖u t‖ * ‖(T.energyToDual.compLp u) t‖
  rw [ht,hu,mul_comm,← real_inner_self_eq_norm_sq,← T.energyToDual_apply]
  exact (le_abs_self _).trans ((T.energyToDual (u t)).le_opNorm (u t))

end SingleControl.AppendixEstimates
