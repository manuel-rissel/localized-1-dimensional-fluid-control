module
public import SingleControl.JumpEnergyMixed
public import SingleControl.PhaseTorusThrough

/-! Euclidean Jacobian growth in both directions, with no mean restriction. -/

@[expose] public noncomputable section
namespace SingleControl.HigherTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic realize_injective)
open PhysicalPhaseSpace (solenoidalFields smoothStates)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open CoreTransportSobolev (projectedMixed)
open SingleControl.Energy.Torus
open CanonicalLinearizedProjection (Family)
open Planar.Linearised
open scoped Topology ContDiff InnerProductSpace Interval
attribute [local irreducible] TorusSobolev.HasOrder
variable {F : Family} {Y Z W : ℝ → SmoothField} {v : SmoothField}
  {S a b t : ℝ} {M : ℝ → ℝ}

open PhysicalEnergy (unitCell)

theorem square_bound {f d : ℝ → ℝ} (hab : a ≤ b) (hM : Continuous M)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc a b, |d t| ≤ 2 * M t * f t) :
    f b ≤ Real.exp (2 * ∫ r in a..b, M r) * f a ∧
      f a ≤ Real.exp (2 * ∫ r in a..b, M r) * f b := by
  let u (t : ℝ) := Real.exp (2 * ∫ r in t..b, M r) * f t
  let v (t : ℝ) := Real.exp (2 * ∫ r in a..t, M r) * f t
  have hu (t) (ht : t ∈ Icc a b) : HasDerivAt u
      (Real.exp (2 * ∫ r in t..b, M r) * (d t - 2 * M t * f t)) t := by
    have hi := intervalIntegral.integral_hasDerivAt_left (hM.intervalIntegrable t b)
      hM.stronglyMeasurable.stronglyMeasurableAtFilter hM.continuousAt
    convert (hi.const_mul 2).exp.mul (hf t ht) using 1
    ring
  have hv (t) (ht : t ∈ Icc a b) : HasDerivAt v
      (Real.exp (2 * ∫ r in a..t, M r) * (d t + 2 * M t * f t)) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hM.intervalIntegrable a t)
      hM.stronglyMeasurable.stronglyMeasurableAtFilter hM.continuousAt
    convert (hi.const_mul 2).exp.mul (hf t ht) using 1
    ring
  have h₁ : AntitoneOn u (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => Real.exp (2 * ∫ r in t..b, M r) * (d t - 2 * M t * f t))
      (convex_Icc a b) (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hu t (interior_subset ht)).hasDerivWithinAt)
    exact fun t ht => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (abs_le.mp (hd _ (interior_subset ht))).2)
  have h₂ : MonotoneOn v (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => Real.exp (2 * ∫ r in a..t, M r) * (d t + 2 * M t * f t))
      (convex_Icc a b) (fun t ht => (hv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hv t (interior_subset ht)).hasDerivWithinAt)
    exact fun t ht => mul_nonneg (Real.exp_pos _).le
      (neg_le_iff_add_nonneg.mp (abs_le.mp (hd _ (interior_subset ht))).1)
  have hl := left_mem_Icc.mpr hab
  have hr := right_mem_Icc.mpr hab
  simpa only [u,v,intervalIntegral.integral_same,mul_zero,Real.exp_zero,one_mul]
    using And.intro (h₁ hl hr hab) (h₂ hl hr hab)

def Majorant (Y : ℝ → SmoothField) (S : ℝ) (M : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ x ∈ unitCell, ‖Energy.gradientOperator (Y t) x‖ ≤ M t

def kineticRate (Y W : ℝ → SmoothField) (t : ℝ) :=
  2 * (inner ℂ (-(PhysicalDifferenceEnergy.mixed 0 (Y t) (W t)).val)
    (realize 0 (W t)).val).re

theorem rate_bound (hy : ∀ t ∈ Icc 0 S, Y t ∈ solenoidalFields)
    (hM : Majorant Y S M) (hw : Linearized Y 0 S W) (ht : t ∈ Icc 0 S) :
    |kineticRate Y W t| ≤ 2 * M t * ‖(realize 0 (W t)).val‖^2 := by
  rw [kineticRate,inner_neg_left,Complex.neg_re,abs_mul,abs_neg,abs_of_pos zero_lt_two,mul_assoc]
  have he := JumpEnergy.Periodic.sharp_mixed (hy t ht) (hw.sol t ht) (hM t ht)
  exact mul_le_mul_of_nonneg_left he zero_le_two

theorem rate_derivative (hw : Linearized Y 0 S W) (ht : t ∈ Icc 0 S) :
    HasDerivAt (fun r => ‖(realize 0 (W r)).val‖^2) (kineticRate Y W t) t := by
  apply PhysicalEnergyEvolution.norm_sq_hasDerivAt
  exact ((TorusSobolev.inclusion ((0:ℕ):ℝ) (Nat.cast_nonneg _)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t (hw.deriv 0 t ht)

end SingleControl.HigherTorus
