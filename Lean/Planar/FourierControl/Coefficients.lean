module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Characters

/-! # Exact Fourier support, zero mean and detection of omitted modes -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open SmoothFourierSynthesis
open Complex (I)

theorem combined_coeff (m : ℕ) (k : Freq) (j : Frequency) (i : Fin 2) :
    fourier (realize m (phases.cosine k)).val j i +
      I * fourier (realize m (phases.sine k)).val j i =
    (coordinate (tangent k) i : ℂ) * (if frequency k = j then 1 else 0) := by
  rw [component_coeff,component_coeff]
  have h := congrArg (coefficientCLM j) (harmonic_pair k (tangent k) i)
  rw [map_add,map_smul,map_smul,coefficientCLM_character] at h
  exact h

theorem supported (m : ℕ) {k : Freq} {j : Frequency} (hp : pair j ≠ k) (hn : pair j ≠ -k) :
    fourier (realize m (phases.cosine k)).val j = 0 ∧
    fourier (realize m (phases.sine k)).val j = 0 := by
  have hp' : frequency k ≠ j := fun h => hp (h ▸ pair_frequency k)
  have hn' : frequency (-k) ≠ j := fun h => hn (h ▸ pair_frequency (-k))
  have hall (i : Fin 2) :
      fourier (realize m (phases.cosine k)).val j i = 0 ∧
      fourier (realize m (phases.sine k)).val j i = 0 := by
    have h := combined_coeff m k j i
    have h' := combined_coeff m (-k) j i
    rw [ite_eq_right hp',mul_zero] at h
    rw [ite_eq_right hn',mul_zero,phases.cos_neg,phases.sin_neg,map_neg,
      show (-(realize m (phases.cosine k))).val = -(realize m (phases.cosine k)).val from rfl,
      map_neg,show (∀ w : FourierLeray.FourierL2, (-w) j i = -(w j i)) from fun _ => rfl] at h'
    constructor
    · linear_combination (h - h') / 2
    · apply (mul_eq_zero.mp (show I * fourier (realize m (phases.sine k)).val j i = 0 by
        linear_combination (h + h') / 2)).resolve_left Complex.I_ne_zero
  exact ⟨PiLp.ext fun i => (hall i).1,PiLp.ext fun i => (hall i).2⟩

theorem zero_mean (k : Freq) :
    PhysicalMean.physicalMean (phases.cosine k) = 0 ∧
    PhysicalMean.physicalMean (phases.sine k) = 0 := by
  rw [PhysicalMean.physicalMean_zero_iff 0 _ (smooth _) (periodic _),
    PhysicalMean.physicalMean_zero_iff 0 _ (smooth _) (periodic _),
    ← TorusFourier.fourier_zero_eq_mean,← TorusFourier.fourier_zero_eq_mean]
  change fourier (realize 0 (phases.cosine k)).val 0 = 0 ∧
    fourier (realize 0 (phases.sine k)).val 0 = 0
  by_cases h : k = 0
  · rw [h,phases.cos_zero,phases.sin_zero,map_zero,show (0 : TorusSobolev.Sobolev ((0 : ℕ) : ℝ)).val = 0 from rfl,map_zero]
    exact ⟨rfl,rfl⟩
  exact supported 0 (Ne.symm h) (by simpa using h)

theorem excited (m : ℕ) {k : Freq} (h : k ≠ 0) :
    fourier (realize m (phases.cosine k)).val (frequency k) ≠ 0 ∨
    fourier (realize m (phases.sine k)).val (frequency k) ≠ 0 := by
  by_contra! hn
  apply h
  have e (i : Fin 2) := combined_coeff m k (frequency k) i
  simp only [hn.1,hn.2,PiLp.zero_apply,mul_zero,add_zero,ite_true,mul_one] at e
  have e₀ := e 0
  have e₁ := e 1
  simp [tangent,coordinate,coords,turn] at e₀ e₁
  apply Prod.ext <;> change _ = (0 : ℤ)
  · exact_mod_cast e₁.symm
  · exact_mod_cast e₀

end Planar.FourierControl
