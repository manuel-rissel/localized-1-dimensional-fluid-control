module
public import SingleControl.ClockAdjusted
public import SingleControl.ClockChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Uniform bounds for the integral loss and time L² error -/
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff
set_option maxHeartbeats 700000

variable {T a b h ρ R s t x κ γ : ℝ} {n : ℕ} {i j : Fin n}
  {σ : Fin n → Pulse.Slot} {f χ : ℝ → ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ} {I : Set ℝ}

variable {M : ℝ}
variable (m : Timing T a b h ρ σ)
include m

theorem Timing.loss_point (hf : |f t| ≤ M) :
    |f t - (f * mask ρ σ) t| ≤ M := by
  rw [Pi.mul_apply,← mul_one_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (m.mask_range t).2)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (m.mask_range t).1)).trans hf

theorem Timing.loss_squared (hf : Continuous f) (hb : ∀ t ∈ Icc 0 T, |f t| ≤ M) :
    (∫ t in Icc 0 T, ‖f t - (f * mask ρ σ) t‖^2) ≤ n*(4*ρ^2)*M^2 := by
  refine integrate_change (σ := σ) measurableSet_Icc (sq_nonneg _) ?_ ?_ ?_
  · exact ((hf.sub (hf.mul (mask_smooth ρ σ).continuous)).norm.pow 2).integrableOn_Icc
  · intro t ht
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (m.loss_point (hb _ ht)) _
  intro t ht
  simp [m.unmodified ht]

theorem Timing.loss_bound (hf : Continuous f) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 T, |f t| ≤ M) (ht : t ∈ Icc 0 T) :
    |loss ρ t σ f| ≤ n*(4*ρ^2)*M := by
  have hc := hf.mul (mask_smooth ρ σ).continuous
  rw [loss,primitive,primitive,← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) (hc.intervalIntegrable _ _),intervalIntegral.integral_of_le ht.1,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integrate_change (σ := σ) measurableSet_Ioc hM ?_ ?_ ?_)
  · exact (hf.sub hc).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · intro x hx
    rw [Real.norm_eq_abs]
    exact m.loss_point (hb _ ⟨hx.1.le,hx.2.trans ht.2⟩)
  intro x hx
  simp [m.unmodified hx]

end SingleControl.Clock
