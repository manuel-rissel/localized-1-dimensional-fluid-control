module

public import SingleControl.PulseCancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates for the ordinary drift functional

The sampled vorticity norm is only needed inside each pulse. This allows
the endpoint values to have jumps. Outside the pulses the signed train
vanishes identically.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T Δ V B R C : ℝ} {Z : ℝ → Scalar Ω} {ρ : ℝ → ℝ} {A : ι → ℝ}

def drift (T : ℝ) (p : ι → Slot) (ρ : ℝ → ℝ) (Z : ℝ → Scalar Ω) (η : Scalar Ω) : ℝ :=
  ∫ t in Icc 0 T, train p t * (ρ t * ⟪Z t,η⟫_ℝ)

/-- The uniformity constant is the sum of the slot masses weighted by
the local bound on vorticity. -/
structure DriftData (T Δ C R : ℝ) (p : ι → Slot) (ρ : ℝ → ℝ) (Z : ℝ → Scalar Ω)
    (A : ι → ℝ) : Prop where
  pos : 0 ≤ T
  packed : Packed T Δ p
  time : Continuous ρ
  size : ∀ t ∈ Icc 0 T, |ρ t| ≤ R
  meas : AEStronglyMeasurable Z (volume.restrict (Icc 0 T))
  sample : ∀ i, ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ (p i).window → ‖Z t‖ ≤ A i
  weighted : ∑ i, (p i).bound * A i ≤ C

namespace DriftData
variable (d : DriftData T Δ C R p ρ Z A)
include d

theorem slot (i : ι) (η : Scalar Ω) :
    IntegrableOn (fun t => (p i).signal t * (ρ t * ⟪Z t,η⟫_ℝ)) (Icc 0 T) ∧
    |∫ t in Icc 0 T, (p i).signal t * (ρ t * ⟪Z t,η⟫_ℝ)| ≤
      (p i).bound * A i * (R * ‖η‖) := by
  have hk : Integrable (p i).signal (volume.restrict (Icc 0 T)) :=
    (p i).smooth.continuous.integrableOn_Icc
  have hi := hk.norm.mul_const (A i * (R * ‖η‖))
  have hm : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ‖(p i).signal t * (ρ t * ⟪Z t, η⟫_ℝ)‖ ≤ ‖(p i).signal t‖ * (A i * (R * ‖η‖)) := by
    filter_upwards [d.sample i,ae_restrict_mem measurableSet_Icc] with t hz ht
    by_cases h : t ∈ (p i).window
    · rw [norm_mul,norm_mul,Real.norm_eq_abs (ρ t)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [mul_left_comm (A i)]
      exact mul_le_mul (d.size _ ht)
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hz h) (norm_nonneg _)))
        (norm_nonneg _) ((abs_nonneg _).trans (d.size t ht))
    · rw [slot_zero _ h,zero_mul,norm_zero,zero_mul]
  refine ⟨hi.mono' ?_ hm,?_⟩
  · exact hk.aestronglyMeasurable.mul
      (d.time.aestronglyMeasurable.mul (d.meas.inner aestronglyMeasurable_const))
  · have ht := norm_integral_le_of_norm_le hi hm
    rwa [integral_mul_const,slot_abs (slot_in_time d.packed i),← mul_assoc,
      Real.norm_eq_abs] at ht

theorem bound (η : Scalar Ω) :
    |drift T p ρ Z η| ≤ C * (R * ‖η‖) := by
  have ht := d.pos
  have hR := (abs_nonneg _).trans (d.size 0 (left_mem_Icc.mpr ht))
  simp only [drift,train,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => (d.slot i η).1)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right d.weighted (mul_nonneg hR (norm_nonneg _)))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => (d.slot i η).2)

theorem integrable (η : Scalar Ω) :
    IntegrableOn (fun t => train p t * (ρ t * ⟪Z t,η⟫_ℝ)) (Icc 0 T) := by
  simp only [train, Finset.sum_mul]
  exact integrable_finsetSum _ (fun i _ => (d.slot i η).1)

theorem diff (η ζ : Scalar Ω) :
    |drift T p ρ Z η - drift T p ρ Z ζ| ≤ C * (R * ‖η - ζ‖) := by
  have h := d.bound (η-ζ)
  unfold drift at *
  rw [← integral_sub (d.integrable η) (d.integrable ζ)]
  simpa only [inner_sub_right,mul_sub] using h

theorem cancel (η : Scalar Ω)
    (hB : 0 ≤ B) (hb : ∀ i, (p i).bound ≤ B)
    (hv : Variation T V (fun t => ρ t * ⟪Z t,η⟫_ℝ)) :
    |drift T p ρ Z η| ≤ B * V :=
  cancel_variation d.pos d.packed (fun i => (d.slot i η).1) hB hb hv

end DriftData
end SingleControl.Pulse.Cartesian
