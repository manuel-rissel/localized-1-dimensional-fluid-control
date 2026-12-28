module
public import SingleControl.LabelResult
import Mathlib.Tactic.Linarith

/-! # A uniform size bound for choosing the next duration -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket SingleControl.Chart
open scoped Topology ContDiff
variable {K K' Ω Γ A E U C : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}
variable {Y Z} {b b' t' q M M' N ρ ρ' B ε η ι : ℝ} {H I : Set Plane}
  {a : Plane → ℝ → Plane} {x y z : Scalar Ω}

local notation "μ" => volume.restrict Ω

def mass (h : Bornology.IsBounded Ω) : ℝ :=
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr h.measure_lt_top.ne
  ‖Lp.const 2 μ (1 : ℝ)‖

theorem mass_nonneg (h : Bornology.IsBounded Ω) : 0 ≤ mass h := norm_nonneg _

theorem norm_bound (h : Bornology.IsBounded Ω) (hx : ∀ᵐ y ∂μ, |x y| ≤ M) :
    ‖x‖ ≤ M * mass h := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr h.measure_lt_top.ne
  change ‖x‖ ≤ M * ‖Lp.const 2 μ (1 : ℝ)‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hx,Lp.coeFn_const 2 μ (1 : ℝ)] with y hy he
  simpa only [he,Function.const_apply,norm_one,mul_one,Real.norm_eq_abs] using hy

theorem FollowsLeg.bound (h : FollowsLeg Ω I R d a x y M M' q ι)
    (hb : Bornology.IsBounded Ω) (hm : 0 ≤ M) : ‖y‖ ≤ ‖x‖ + ι + M' * mass hb := by
  have hi : Tracks ∅ x 0 ‖x‖ M 0 := by
    refine ⟨0,by simp,?_,by simp⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with w hw
    rw [hw]
    simpa using hm
  have hr : Readable Ω ∅ ∅ a 0 0 M q 0 := by simp [Readable]
  obtain ⟨z,hz,hz',_⟩ := h ∅ (by simp [Clear]) _ _ _ _ _ _ le_rfl le_rfl hi hr
  exact (norm_le_norm_sub_add y z).trans (add_le_add hz (norm_bound hb hz'))

end SingleControl.Reversal
