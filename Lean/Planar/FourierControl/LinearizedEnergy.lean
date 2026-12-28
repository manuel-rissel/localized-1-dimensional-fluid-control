module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.LocalForward
public import FlowAnalysis.HydrodynamicError

/-! # Stability of the linearized Euler graph with respect to the energy norm -/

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

open CoreTransportSobolev (projectedMixed)
open PhysicalEnergy (derivativeBound)
open PhysicalEnergyEvolution (norm_sq_hasDerivAt linearized_energy_derivative_bound)
open PhysicalTranslation (translate operator_hasDerivAt operator_realize)
open TorusSobolev (inclusion)

variable {Y U W : ℝ → SmoothField} {s S : ℝ}

theorem Linearized.sub (hu : Linearized Y s S U) (hw : Linearized Y s S W) :
    Linearized Y s S (fun t => U t - W t) := by
  refine ⟨fun t ht => solenoidalFields.sub_mem (hu.sol t ht) (hw.sol t ht),?_⟩
  intro m t ht
  have he : projectedMixed m (Y t) (U t - W t : SmoothField) (smooth _) (smooth _)
      (periodic _) (periodic _) =
      projectedMixed m (Y t) (U t) (smooth _) (smooth _) (periodic _) (periodic _) -
      projectedMixed m (Y t) (W t) (smooth _) (smooth _) (periodic _) (periodic _) :=
    HydrodynamicError.projectedMixed_sub_right m _ _ _ (smooth _) (smooth _) (smooth _)
      (periodic _) (periodic _) (periodic _)
  simp only [map_sub,he,neg_sub]
  simpa only [Pi.sub_def,neg_sub_neg] using (hu.deriv m t ht).sub (hw.deriv m t ht)

theorem Linearized.shift (hw : Linearized Y s S W) (p : Plane)
    (hy : ∀ t ∈ Icc s S, translate p (Y t) = Y t) :
    Linearized Y s S (fun t => translate p (W t)) := by
  refine ⟨fun t ht => ForcedGeometry.translated_solenoidal p (hw.sol t ht),?_⟩
  intro m t ht
  have hd := operator_hasDerivAt m p (hw.deriv m t ht)
  simp only [map_neg,operator_realize,ForcedGeometry.operator_mixed,hy t ht] at hd
  exact hd

def cost (D s S : ℝ) := Real.exp ((4*D+1) * (S-s))

theorem Linearized.energy (hw : Linearized Y s S W) (hs : s ≤ S)
    (hy : ∀ t ∈ Icc s S, Y t ∈ solenoidalFields) {D : ℝ}
    (hb : ∀ t ∈ Icc s S, derivativeBound (Y t) ≤ D) :
    ‖(realize 1 (W S)).val‖^2 ≤ cost D s S * ‖(realize 1 (W s)).val‖^2 := by
  let z := fun t => (realize 1 (W t)).val
  let v := fun t => -(projectedMixed 1 (Y t) (W t) (smooth _) (smooth _)
    (periodic _) (periodic _)).val
  let d := fun t => 2 * (inner ℂ (v t) (z t)).re
  have hd (t) (ht : t ∈ Icc s S) : HasDerivAt (fun q => ‖z q‖^2) (d t) t := by
    apply norm_sq_hasDerivAt
    exact ((inclusion ((1:ℕ):ℝ) (Nat.cast_nonneg _)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t (hw.deriv 1 t ht)
  refine FiniteSwitchGronwall.endpoint_le_exp_mul (f := fun t => ‖z t‖^2) (f' := d)
    (C := 4*D+1) ∅ hs (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht _ => hd t (Ioo_subset_Icc_self ht)) ?_
  intro t ht _
  have ht' := Ioo_subset_Icc_self ht
  have h := linearized_energy_derivative_bound 1 (Y t) (W t)
    (smooth _) (smooth _) (periodic _) (periodic _) (hy t ht') (hw.sol t ht')
    (v t) 0 (neg_add_cancel _)
  rw [norm_zero,zero_pow (by decide),add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (by have := hb t ht'; linarith) (sq_nonneg _))

theorem energy_continuous : Continuous (fun z : H1 => ‖z.val‖^2) :=
  (inclusion ((1:ℕ):ℝ) (Nat.cast_nonneg _)).continuous.norm.pow 2

end Planar.FourierControl
