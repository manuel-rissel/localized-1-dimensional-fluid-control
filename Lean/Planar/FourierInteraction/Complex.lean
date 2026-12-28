module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierInteraction.Symbol
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Equation (6.3) on the physical plane

We differentiate the exponential fields before applying the Fourier projection.
The derivative is real-linear in the direction. On a complex multiple of a real
direction, its complex-linear extension pulls the multiplier outside.
-/

@[expose] public section
noncomputable section
namespace Planar.FourierInteraction

open Planar.Fourier FlowAnalysis
open FlowAnalysis.FourierLeray (Coefficient)
open Complex (I)
open Real (pi)

def phase (k : Freq) : Plane →L[ℝ] ℝ :=
  (k.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (k.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem phase_apply (k : Freq) (x : Plane) :
    phase k x = k.1 * x.1 + k.2 * x.2 := rfl

theorem phase_add (k l : Freq) (x : Plane) :
    phase (k + l) x = phase k x + phase l x := by
  simp [phase_apply]
  ring

theorem phase_tangent (k l : Freq) :
    phase l (tangent k) = (wedge k l : ℝ) := by
  simp [phase_apply, tangent, coords, turn, wedge]
  ring

theorem phase_coords (k n : Freq) :
    phase k (coords n) = (ip k n : ℝ) := by
  simp [phase_apply, coords, ip]

def wave (k : Freq) (x : Plane) : ℂ := Complex.exp ((phase k x : ℂ) * I)

def mode (k : Freq) (x : Plane) : Coefficient := wave k x • amplitude k

theorem wave_add (k l : Freq) (x : Plane) :
    wave (k + l) x = wave k x * wave l x := by
  rw [wave, phase_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem mode_periodic (k n : Freq) (x : Plane) :
    mode k (x + (2 * pi) • coords n) = mode k x := by
  unfold mode wave
  rw [map_add, map_smul, smul_eq_mul, phase_coords, Complex.ofReal_add,
    add_mul, Complex.exp_add]
  have h : (((2 * pi) * (ip k n : ℝ) : ℝ) : ℂ) * I =
      (ip k n : ℂ) * (2 * (pi : ℂ) * I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The complex extension of the directional derivative along Jk times its wave. -/
def convect (k l : Freq) (x : Plane) : Coefficient :=
  wave k x • fderiv ℝ (mode l) x (tangent k)

theorem derivative_mode (l : Freq) (x d : Plane) :
    fderiv ℝ (mode l) x d = (wave l x * (I * (phase l d : ℂ))) • amplitude l := by
  have hf := ((Complex.ofRealCLM.comp (phase l)).hasFDerivAt (x := x)).mul_const I
  exact congrArg (fun A : Plane →L[ℝ] Coefficient => A d) (hf.cexp.smul_const (amplitude l)).fderiv

theorem convect_forward (k l : Freq) (x : Plane) :
    convect k l x = (I * (wedge k l : ℂ) * wave (k + l) x) • amplitude l := by
  rw [convect, derivative_mode, phase_tangent, Complex.ofReal_intCast, wave_add, smul_smul]
  congr 1
  ring

theorem convect_reverse (k l : Freq) (x : Plane) :
    convect l k x = -(I * (wedge k l : ℂ) * wave (k + l) x) • amplitude k := by
  have h : wedge l k = -wedge k l := by unfold wedge; ring
  rw [convect_forward, h, Int.cast_neg, mul_neg, neg_mul, add_comm l k]

theorem amplitude_sub (k l : Freq) :
    amplitude (l - k) = amplitude l - amplitude k := by
  ext i : 1
  fin_cases i <;> simp [amplitude, frequency, turn]
  ring

/-- In particular the sum is a single wave. This identifies its frequency
before the multiplier is applied. -/
theorem cross_terms (k l : Freq) (x : Plane) :
    convect k l x + convect l k x =
      (I * wave (k + l) x) • ((wedge k l : ℂ) • amplitude (l - k)) := by
  rw [convect_forward, convect_reverse, neg_smul, ← sub_eq_add_neg, ← smul_sub,
    ← amplitude_sub, smul_smul, mul_right_comm]

theorem opposite_cancel {k l : Freq} (h : k + l = 0) (x : Plane) :
    convect k l x + convect l k x = 0 := by
  simp [cross_terms, opposite h]

/-- Equation (6.3), with the constant-mode case included. -/
theorem fourier_mode_interaction (k l : Freq) (x : Plane) :
    FourierLeray.multiplier (frequency (k + l)) (convect k l x + convect l k x) =
      (I * (multiplier k l : ℂ)) • mode (k + l) x := by
  rw [cross_terms, map_smul, projected_amplitude, mode, smul_smul, smul_smul, mul_right_comm]

theorem interaction_vanishes {k l : Freq}
    (h : wedge k l = 0 ∨ lenSq k = lenSq l) (x : Plane) :
    FourierLeray.multiplier (frequency (k + l)) (convect k l x + convect l k x) = 0 := by
  have hz : multiplier k l = 0 := by
    by_contra hn
    obtain ⟨hw, he⟩ := (multiplier_ne_zero k l).mp hn
    exact h.elim hw he
  simp [fourier_mode_interaction, hz]

end Planar.FourierInteraction
