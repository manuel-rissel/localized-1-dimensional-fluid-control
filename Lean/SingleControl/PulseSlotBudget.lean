module

public import SingleControl.PulseSlotLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common constants for all short lifted balances
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace ENNReal

set_option maxHeartbeats 550000

variable {Ω Γ : Set Plane} {s : Slot} {T g A B C X : ℝ}
  {dom : Domain Ω Γ} {z : Scalar Ω} {D V : H Ω} {F : ℝ → H Ω} {a : ℝ → ℝ}

theorem short_integral (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (hg : 0 ≤ g)
    {f : ℝ → ℝ} (hi : IntegrableOn f (Icc 0 T)) (hn : ∀ r, 0 ≤ f r) :
    (∫ r in Icc 0 (span s g), f (shift s g r)) ≤ ∫ r in Icc 0 T, f r := by
  unfold shift
  rw [Slice.shifted hg]
  have hsub : Icc (origin s g) s.stop ⊆ Icc 0 T := Icc_subset_Icc hz ht
  exact setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall fun _ => @hsub _)

theorem abs_signal (s : Slot) (T : ℝ) (hs : Flux.times s.stop s.r ⊆ Icc 0 T) :
    (∫ r in Icc 0 T, ‖s.signal r‖) = s.bound := by
  have he : (fun r => ‖s.signal r‖) =
      (Flux.times s.stop s.r).indicator (fun r => ‖s.signal r‖) := by
    funext t
    by_cases h : t ∈ Flux.times s.stop s.r
    · rw [indicator_of_mem h]
    have hz : s.signal t = 0 := Function.notMem_support.mp fun hh =>
      h (Ioo_subset_Icc_self (s.support (subset_tsupport _ hh)))
    rw [indicator_of_notMem h,hz,norm_zero]
  rw [he,setIntegral_indicator (t := Flux.times s.stop s.r) measurableSet_Icc,
    inter_eq_self_of_subset_right hs,Flux.integral_signal]

def chargeBudget (dom : Domain Ω Γ) (z : Scalar Ω) (V : H Ω) (A B C T X : ℝ) :=
  cost dom z V A B C*T+(A*B*‖V‖)*X

theorem charge_budget (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (hg : 0 ≤ g)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : s.bound ≤ X) :
    (∫ r in Icc 0 (span s g), charge dom z V A B C (s.signal (shift s g r))) ≤
      chargeBudget dom z V A B C T X := by
  have hs : Flux.times s.stop s.r ⊆ Icc 0 T := Icc_subset_Icc (hz.trans (sub_le_self _ hg)) ht
  have hT := (hs (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))).1.trans ht
  have h₁ : IntegrableOn (fun _ => cost dom z V A B C) (Icc (0:ℝ) T) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h₂ : IntegrableOn (fun r => A*B*‖V‖*‖s.signal r‖) (Icc 0 T) :=
    (s.smooth.continuous.norm.integrableOn_Icc).const_mul _
  refine (short_integral (f := fun r => charge dom z V A B C (s.signal r))
    hz ht hg (h₁.add h₂) (fun _ => charge_nonneg _ _ _ hA hB _ _)).trans ?_
  unfold charge chargeBudget
  rw [integral_add h₁ h₂,integral_const_mul,abs_signal s T hs,setIntegral_const,
    Real.volume_real_Icc,sub_zero,max_eq_left hT,smul_eq_mul,mul_comm T]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity))

def forceBudget (D : H Ω) (A T X : ℝ) := 2*X+2*(A*‖D‖)^2*T

theorem body_square (hf : MemLp F 2 (time T)) (ha : Continuous a) (D : H Ω) :
    MemLp (bodyLift F a D) 2 (time T) :=
  ((turnField Ω).comp_memLp' hf).sub ((ha.smul (continuous_const (y := D))).continuousOn.memLp_of_subset_isCompact
    isCompact_Icc measurableSet_Icc (Subset.refl _))

theorem force_budget (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (hg : 0 ≤ g)
    (hf : MemLp F 2 (time T)) (ha : Continuous a) (D : H Ω)
    (hm : ∀ t ∈ Icc 0 T, |a t| ≤ A) (hx : (∫ r in Icc 0 T, ‖F r‖^2) ≤ X) :
    (∫ r in Icc 0 (span s g), ‖bodyLift F a D (shift s g r)‖^2) ≤ forceBudget D A T X := by
  have hT : 0 ≤ T := by unfold origin at hz; linarith [sq_nonneg s.r]
  have h₁ : IntegrableOn (fun r => ‖bodyLift F a D r‖^2) (Icc 0 T) :=
    (body_square hf ha D).integrable_norm_pow (by norm_num)
  have h₂ : IntegrableOn (fun r => 2*‖F r‖^2) (Icc 0 T) :=
    (hf.integrable_norm_pow (by norm_num)).const_mul _
  have h₃ : IntegrableOn (fun _ => 2*(A*‖D‖)^2) (Icc (0:ℝ) T) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (short_integral (f := fun r => ‖bodyLift F a D r‖^2)
    hz ht hg h₁ (fun _ => sq_nonneg _)).trans ?_
  refine (setIntegral_mono_ae_restrict h₁ (h₂.add h₃) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hb := norm_sub_le (turnField Ω (F r)) (a r • D)
    rw [turnField_norm,norm_smul,Real.norm_eq_abs] at hb
    have hh := hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (hm r hr) (norm_nonneg _)))
    refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖F r‖-A*‖D‖)]
  · simp only [Pi.add_apply]
    rw [integral_add h₂ h₃,integral_const_mul,setIntegral_const,Real.volume_real_Icc,sub_zero,
      max_eq_left hT,smul_eq_mul,mul_comm T]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) le_rfl

end SingleControl.Pulse.Cartesian.SlotEnergy
