module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierInteraction
public import Planar.FiniteControls.Terminal

/-! # Fourier characters and the real-mode convention -/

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

open SmoothFourierSynthesis TorusSmooth SobolevLens
open Complex (I)
open LocalTorusForcing (toTorus)

def pair (j : Frequency) : Freq := (j 0, j 1)

@[simp] theorem pair_frequency (k : Freq) : pair (frequency k) = k := rfl

@[simp] theorem frequency_pair (j : Frequency) : frequency (pair j) = j := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem pair_zero : pair 0 = 0 := rfl

@[simp] theorem pair_neg (j : Frequency) : pair (-j) = -pair j := rfl

@[simp] theorem pair_add (i j : Frequency) : pair (i + j) = pair i + pair j := rfl

@[simp] theorem frequency_zero : frequency 0 = 0 := by
  exact frequency_pair 0

@[simp] theorem frequency_neg (k : Freq) : frequency (-k) = -frequency k := by
  simpa only [pair_neg,pair_frequency] using frequency_pair (-frequency k)

theorem character_angle (k : Freq) (p : FourierInteraction.Plane) :
    character (frequency k) p = Complex.exp (angle k p * I) := by
  rw [character,TorusDerivatives.mFourier_pullback,_root_.fourier_coe_apply,
    _root_.fourier_coe_apply,← Complex.exp_add]
  congr 1
  simp [angle_apply,period,phase_apply,frequency]
  ring

theorem character_parts (j : Frequency) (p : FourierInteraction.Plane) :
    character j p = (Real.cos (angle (pair j) p) : ℂ) + Real.sin (angle (pair j) p) * I := by
  have h := character_angle (pair j) p
  rw [frequency_pair,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at h
  exact h

def coordinate (a : FourierInteraction.Plane) (i : Fin 2) : ℝ := ![a.1,a.2] i

def component (v : SmoothField) (i : Fin 2) : C(TorusFourier.Torus,ℂ) :=
  (ofPeriodicPlanar v (smooth _) (periodic _) i).val

theorem component_apply (v : SmoothField) (i : Fin 2) (p : FourierInteraction.Plane) :
    component v i (toTorus p) = (coordinate (v.val p) i : ℂ) := by
  fin_cases i <;> rfl

theorem component_coeff (m : ℕ) (v : SmoothField) (i : Fin 2) (j : Frequency) :
    fourier (realize m v).val j i = coefficientCLM j (component v i) := by
  rw [coefficientCLM_apply]
  exact TorusSmooth.vectorL2_fourier_component (ofPeriodicPlanar v (smooth _) (periodic _)) j i

theorem harmonic_pair (k : Freq) (a : FourierInteraction.Plane) (i : Fin 2) :
    component (cosine k a) i + I • component (sine k a) i =
      (coordinate a i : ℂ) • UnitAddTorus.mFourier (frequency k) := by
  apply ContinuousMap.ext
  intro q
  obtain ⟨p,rfl⟩ := LocalTorusForcing.toTorus_surjective q
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,component_apply,
    smul_eq_mul,cosine_apply,sine_apply]
  rw [show UnitAddTorus.mFourier (frequency k) (toTorus p) = _ from
    character_parts (frequency k) p,pair_frequency]
  fin_cases i <;> simp [coordinate] <;> ring

end Planar.FourierControl
