module
public import SingleControl.CalibrationVariationLeft
public import SingleControl.PulsePrefix
public import SingleControl.PulseDualLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Variation estimate for a signed time slot -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 800000

variable {Γ Ω : Set Plane} {T a b t x y j h τ V C : ℝ} {u g : ℝ → ℝ}
  {n : ℕ} {p : Fin n → Slot} {v : Fin n → ℝ}

open SingleControl.Pulse.Cartesian.Flux
variable {s : Slot} {σ : ℝ → ℝ} {μ Δ : ℝ}

theorem slot_estimate (hu : Controls T u g)
    (h₀ : 0 ≤ s.stop-s.r^2) (hT : s.stop ≤ T) (hj : Tendsto u (𝓝[<] s.stop) (𝓝 j))
    (hi : IntegrableOn u (Icc 0 T)) (hs : Continuous σ)
    (hm : (∫ t in times s.stop s.r, σ t) = μ*h)
    (hb : (∫ t in times s.stop s.r, ‖σ t‖) ≤ C*h) :
    |μ*h*j - ∫ t in times s.stop s.r, σ t * u t| ≤
      C*h * (g s.stop - g (s.stop-s.r^2)) := by
  have h : s.stop-s.r^2 < s.stop := sub_lt_self _ (pow_pos s.pos _)
  have hd : 0 ≤ g s.stop - g (s.stop-s.r^2) := (abs_nonneg _).trans (hu _ _ h₀ h.le hT)
  have hσ : IntegrableOn σ (times s.stop s.r) := hs.integrableOn_Icc
  have hg := (hi.mono_set (Icc_subset_Icc h₀ hT)).mul_continuousOn hs.continuousOn isCompact_Icc
  simp only [mul_comm (u _)] at hg
  rw [← hm,← integral_mul_const,← integral_sub (hσ.mul_const j) hg,← Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hd)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hσ.norm.mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (j-u t)]
  exact mul_le_mul_of_nonneg_left (variation_left hu h₀ hT ht ⟨h,le_rfl⟩ hj) (norm_nonneg _)

theorem slot_variation_error {σ : Fin n → ℝ → ℝ} (hp : Packed T Δ p)
    (hT : 0 ≤ T) (hv : Variation T V u) (hi : IntegrableOn u (Icc 0 T))
    (hl : ∀ i, Tendsto u (𝓝[<] (p i).stop) (𝓝 (v i)))
    (hs : ∀ i, Continuous (σ i)) (hh : 0 < h) (hc : 0 ≤ C)
    (hm : ∀ i, (∫ t in times (p i).stop (p i).r, σ i t) = μ*h)
    (hb : ∀ i, (∫ t in times (p i).stop (p i).r, ‖σ i t‖) ≤ C*h) :
    |μ*(h * ∑ i, v i) - ∑ i, ∫ t in times (p i).stop (p i).r, σ i t * u t| ≤
      C*h * V := by
  obtain ⟨g,hg,hV⟩ := hv
  rw [← mul_assoc,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((slot_variation hp hg.mono hT).trans hV)
    (mul_nonneg hc hh.le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => slot_estimate hg (hp.afterZero i) ?_ (hl i)
    hi (hs i) (hm i) (hb i)
  exact (slot_in_time hp i ⟨sub_le_self _ (sq_nonneg _),le_rfl⟩).2

theorem cut_integral (h₀ : 0 ≤ s.stop-s.r^2) (σ u : ℝ → ℝ) (τ : ℝ) :
    (∫ r in Ioc (0:ℝ) τ ∩ times s.stop s.r, σ r * u r) =
      ∫ r in times s.stop s.r, σ r * cut τ u r := by
  have he : Ioc (0:ℝ) τ ∩ times s.stop s.r =ᵐ[volume] times s.stop s.r ∩ Iic τ := by
    filter_upwards [Ioc_ae_eq_Icc (a := (0:ℝ)) (b := τ)] with t ht
    change (t ∈ Ioc (0:ℝ) τ) = (t ∈ Icc (0:ℝ) τ) at ht
    apply propext
    simp only [mem_inter_iff,ht,mem_Icc,mem_Iic]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h₀.trans h.1.1,h.2⟩,h.1⟩⟩
  rw [Measure.restrict_congr_set he,← setIntegral_indicator measurableSet_Iic]
  exact integral_congr_ae (Eventually.of_forall fun r => by
    by_cases h : r ∈ Iic τ <;> simp only [cut,indicator,h,ite_true,ite_false,mul_zero])

end SingleControl.Calibration
