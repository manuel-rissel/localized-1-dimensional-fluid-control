module
public import SingleControl.ClockRefund
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Restoring the target integral without increasing cell variation -/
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

variable {M B d : ℝ}

theorem adjusted_smooth (hf : ContDiff ℝ ∞ f) (d : ℝ) :
    ContDiff ℝ ∞ (adjusted ρ σ a d f) :=
  (hf.mul (mask_smooth ρ σ)).add ((refund_smooth a).const_smul d)

theorem adjusted_integral (hf : Continuous f) (t : ℝ) :
    primitive (adjusted ρ σ a d f) t =
    primitive (f*mask ρ σ) t + d * primitive (refund a) t := by
  unfold adjusted primitive
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [intervalIntegral.integral_add (g := fun s => d * refund a s)
    ((hf.mul (mask_smooth ρ σ).continuous).intervalIntegrable _ _)
    (((continuous_const (y := d)).mul (refund_smooth a).continuous).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

variable (m : Timing T a b h ρ σ)
include m

theorem Timing.adjusted_total (hf : Continuous f) (d : ℝ) :
    primitive (adjusted ρ σ a (loss ρ T σ f + d) f) T = primitive f T + d := by
  have ha : a ≤ T := by
    have hv : 0 ≤ (n:ℝ)*h := mul_nonneg (by positivity) m.step.le
    linarith [m.width,m.finish]
  rw [adjusted_integral hf,refund_end m.start ha,mul_one,loss]
  ring

theorem Timing.adjusted_variation (hf : ContDiff ℝ ∞ f) (d : ℝ)
    (h₀ : ∀ t ∈ Icc 0 T, |f t| ≤ M) (h₁ : ∀ t ∈ Icc 0 T, |deriv f t| ≤ M)
    (hB : ∀ x, |deriv bump x| ≤ B) (i : Fin n) :
    (∫ t in strip h σ i, |deriv (adjusted ρ σ a d f) t|) ≤ T*M+M*(4*B) := by
  refine le_trans (le_of_eq ?_) (m.variation hf h₀ h₁ hB i)
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have he : adjusted ρ σ a d f =ᶠ[𝓝 t] (f * mask ρ σ) := by
    filter_upwards [refund_null m.start ((m.gap i).le.trans ht.1)] with r hr
    simp [adjusted,hr]
  rw [he.deriv_eq]

end SingleControl.Clock
