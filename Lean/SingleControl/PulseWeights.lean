module

public import SingleControl.PulseHistory
public import SingleControl.PulseDriftTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing estimates weighted by slot peaks

These estimates use only a square sample bound, the separation count,
and linear upper bounds for radii and signal masses.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T Δ h γ K C R B M : ℝ} {Z : ℝ → Scalar Ω} {ρ : ℝ → ℝ} {S : ι → ℝ}

/-- Here S is a bound on the vorticity during a slot, prior to the jump. -/
structure Weights (h K C : ℝ) (p : ι → Slot) (S : ι → ℝ) : Prop where
  step : 0 < h
  factor : 0 ≤ K
  peak : ∀ i, 0 ≤ S i
  radius : ∀ i, (p i).r ≤ K*h
  mass : ∀ i, (p i).bound ≤ K*h
  count : ∑ _ : ι, h ≤ C
  square : ∑ i, h * S i ^ 2 ≤ C

theorem weights_of_history {a b : ι → ℝ} {U : ℝ → ℝ}
    (w : History.Started Finset.univ a b γ h T)
    (ht : 0 ≤ T) (hB : 0 ≤ B) (hi : IntegrableOn U (Ioc 0 T))
    (hn : ∀ r ∈ Ioc 0 T, 0 ≤ U r) (he : (∫ r in Ioc 0 T, U r) ≤ M)
    (hs : ∀ i, h * S i ^ 2 ≤ B * (h + ∫ r in History.pre a γ h i, U r))
    (hK : 0 ≤ K) (hS : ∀ i, 0 ≤ S i) (hr : ∀ i, (p i).r ≤ K*h)
    (hb : ∀ i, (p i).bound ≤ K*h) :
    Weights h K (max (T/γ) (B*(T/γ+M))) p S :=
  ⟨w.step,hK,hS,hr,hb,(w.count ht).trans (le_max_left _ _),
    (w.samples (E := fun _ => M) ht hB hi hn he (fun i _ => hs i)).trans (le_max_right _ _)⟩

namespace Weights
variable (w : Weights h K C p S)
include w

theorem sum_peak : ∑ i, h * S i ≤ 2*C := by
  have he : ∀ i, h * S i ≤ h + h*S i^2 := by
    intro i
    nlinarith [w.step,mul_nonneg w.step.le (sq_nonneg (S i - 1/2))]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans ?_
  rw [Finset.sum_add_distrib,two_mul]
  exact add_le_add w.count w.square

theorem sum_one_peak : ∑ i, h * (1+S i) ≤ 3*C := by
  simp only [mul_add,mul_one,Finset.sum_add_distrib]
  linarith [w.count,w.sum_peak]

theorem sum_radius : ∑ i, (p i).r * (1+S i) ≤ K*(3*C) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w.sum_one_peak w.factor)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (w.radius i) (add_nonneg zero_le_one (w.peak i))

theorem sum_mass : ∑ i, (p i).bound * S i ≤ K*(2*C) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w.sum_peak w.factor)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (w.mass i) (w.peak i)

theorem small (hB : 0 ≤ B) :
    ∑ i, B*(1+S i)*(p i).r*√√(p i).r ≤ B*(K*(3*C))*√√(K*h) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left w.sum_radius hB) (sqrt_nonneg _))
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have := w.peak i
  have := (p i).pos
  exact mul_le_mul (le_of_eq (by ring)) (sqrt_le_sqrt (sqrt_le_sqrt (w.radius i)))
    (sqrt_nonneg _) (by positivity)

theorem drift_data (ht : 0 ≤ T) (hp : Packed T Δ p)
    (hr : Continuous ρ) (hr' : ∀ t ∈ Icc 0 T, |ρ t| ≤ R)
    (hZ : AEStronglyMeasurable Z (volume.restrict (Icc 0 T)))
    (hz : ∀ i, ∀ᵐ t ∂volume.restrict (Flux.times (p i).stop (p i).r), ‖Z t‖ ≤ S i) :
    DriftData T Δ (K*(2*C)) R p ρ Z S := by
  refine ⟨ht,hp,hr,hr',hZ,?_,w.sum_mass⟩
  intro i
  have he := (ae_restrict_iff' measurableSet_Icc).mp (hz i)
  filter_upwards [ae_restrict_of_ae he] with t ht
  exact fun h => ht (Ioo_subset_Icc_self h)

end Weights
end SingleControl.Pulse.Cartesian
