module
public import SingleControl.ClockVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Variation of a masked smooth background -/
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

variable {B M : ℝ}
variable (m : Timing T a b h ρ σ)
include m

theorem Timing.product_bound (hf : ContDiff ℝ ∞ f)
    (h₀ : ∀ t ∈ Icc 0 T, |f t| ≤ M) (h₁ : ∀ t ∈ Icc 0 T, |deriv f t| ≤ M)
    (ht : t ∈ Icc 0 T) :
    |deriv (f * mask ρ σ) t| ≤ M + M * |deriv (mask ρ σ) t| := by
  rw [deriv_mul (hf.differentiable (by simp) t)
    ((mask_smooth ρ σ).differentiable (by simp) t)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (m.mask_range t).1]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (m.mask_range t).2).trans (h₁ _ ht))
    (mul_le_mul_of_nonneg_right (h₀ _ ht) (abs_nonneg _))

theorem Timing.variation (hf : ContDiff ℝ ∞ f)
    (h₀ : ∀ t ∈ Icc 0 T, |f t| ≤ M) (h₁ : ∀ t ∈ Icc 0 T, |deriv f t| ≤ M)
    (hB : ∀ x, |deriv bump x| ≤ B) (i : Fin n) :
    (∫ t in strip h σ i, |deriv (f * mask ρ σ) t|) ≤ T*M+M*(4*B) := by
  have hT := (m.inside i).1.trans (m.inside i).2
  have hm := (abs_nonneg _).trans (h₀ 0 (left_mem_Icc.mpr hT.le))
  have hh : IntegrableOn (fun _ => M) (strip h σ i) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h' : IntegrableOn (fun t => M * |deriv (mask ρ σ) t|) (strip h σ i) :=
    (((mask_smooth ρ σ).continuous_deriv (by simp)).abs.integrableOn_Icc).const_mul _
  have hi : IntegrableOn (fun t => |deriv (f * mask ρ σ) t|) (strip h σ i) :=
    ((hf.mul (mask_smooth ρ σ)).continuous_deriv (by simp)).abs.integrableOn_Icc
  refine (setIntegral_mono_on hi (hh.add h') measurableSet_Icc
    (fun t ht => m.product_bound hf h₀ h₁ (m.strip_sub i ht))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hh h',integral_const_mul,setIntegral_const,smul_eq_mul]
  have hs := measureReal_mono (μ := volume) (m.strip_sub i) isCompact_Icc.measure_lt_top.ne
  rw [Real.volume_real_Icc,sub_zero,max_eq_left hT.le] at hs
  exact add_le_add (mul_le_mul_of_nonneg_right hs hm)
    (mul_le_mul_of_nonneg_left (m.mask_variation hB i) hm)

end SingleControl.Clock
