module
public import SingleControl.UniformPeriodicEstimate
public import SingleControl.UniformReturnRamp
public import FlowAnalysis.PhysicalDriftLipschitz

/-! # Uniform bounds for kinetic comparison with a full profile pulse -/

@[expose] public noncomputable section
namespace SingleControl.UniformPeriodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization realization_realize physical)
open PhysicalPhaseSpace (smoothStates solenoidalFields mem_smoothStates_iff)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open UniformReturn
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {ν T R B M t d a b c l L : ℝ} {x y z : X} {F G : ℝ → L2}
open PhysicalEnergyEvolution (norm_sq_hasDerivAt abs_real_inner_le_norm)
open PhysicalControlReachability (rhs)
open PhysicalForcedReference (Reference field)
open PhysicalTrajectoryUniqueness (derivativeBound_le_H3)
open EnergyApproximation (velocity memLp_family)
variable {δ H : ℝ} {p q w : SmoothField} {Y Z : ℝ → SmoothField}

open PhysicalPulseBounds (residualConstant viscousConstant viscousConstant_nonneg)
open PhysicalDriftLipschitz (lipschitzConstant rhs_norm_le rhs_sub_norm_le forced_rhs_eq)
open PhysicalFreeBounds (realize_norm_mono)

theorem drift_bound (hν : ν ∈ Icc 0 L) (hH : ‖realize 3 w‖ ≤ H) :
    ‖SmoothFreeEvolution.rhs 0 ν w‖ ≤ residualConstant 0 L H := by
  have hh : 0 ≤ H := (norm_nonneg _).trans hH
  apply (rhs_norm_le 0 hν.1 w ((realize_norm_mono (show 2 ≤ 3 by decide) w).trans hH)).trans
  unfold residualConstant
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hν.2 viscousConstant_nonneg) hh) le_rfl

theorem drift_lipschitz (hν : ν ∈ Icc 0 L)
    (hp : ‖realize 3 p‖ ≤ H) (hq : ‖realize 3 q‖ ≤ H) :
    ‖SmoothFreeEvolution.rhs 0 ν p - SmoothFreeEvolution.rhs 0 ν q‖ ≤
      lipschitzConstant 0 L H * ‖realize 3 (p-q)‖ := by
  have hh : 0 ≤ H := (norm_nonneg _).trans hp
  have hw (v : SmoothField) := realize_norm_mono (show 2 ≤ 3 by decide) v
  apply (rhs_sub_norm_le 0 hν.1 p q ((hw p).trans hp) ((hw q).trans hq)).trans
  have hb := PhysicalDriftLipschitz.lipschitzConstant_nonneg 0 (hν.1.trans hν.2) hh
  exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hν.2 viscousConstant_nonneg)
    le_rfl) (hw _) (norm_nonneg _) hb

theorem track_derivative {f : ℝ → ℝ} {r : ℝ}
    (hw : w ∈ solenoidalFields) (hν : ν ∈ Icc 0 L)
    (hf : HasDerivAt f r t) (h : ‖realize 3 (p + f t • w)‖ ≤ H) :
    ∃ z : U0, HasDerivAt (fun t => realize 0 (p + f t • w)) z t ∧
      ‖rhs 0 ν (p + f t • w) (r • w) - z‖ ≤ residualConstant 0 L H := by
  refine ⟨r • realize 0 w,?_,?_⟩
  · simp only [map_add,map_smul]
    exact (hf.smul_const (realize 0 w)).const_add _
  rw [forced_rhs_eq,PhysicalPhaseSpace.projection_realize _ _ (solenoidalFields.smul_mem r hw),
    map_smul,add_sub_cancel_right]
  exact drift_bound hν h

def pulse (p w : SmoothField) (g : ℝ → ℝ) (a α t : ℝ) := p + (α * g (a+t)) • w

def slope (w : SmoothField) (g : ℝ → ℝ) (a α t : ℝ) := (α * deriv g (a+t)) • w

theorem pulse_track {g : ℝ → ℝ} {α : ℝ} (hg : Ramp a b g) (hα : |α| ≤ M)
    (hp : p ∈ solenoidalFields) (hw : w ∈ solenoidalFields) (hν : ν ∈ Icc 0 L)
    (h : ‖realize 3 p‖ + M * ‖realize 3 w‖ ≤ H) :
    Track ν (b-a) H (residualConstant 0 L H) (pulse p w g a α) (slope w g a α) := by
  have hb (t : ℝ) : ‖realize 3 (pulse p w g a α t)‖ ≤ H := by
    rw [pulse,map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (hg.bound _)).trans hα) (norm_nonneg _))).trans h
  refine ⟨fun t _ => solenoidalFields.add_mem hp (solenoidalFields.smul_mem _ hw),
    fun t _ => hb t,fun t _ => track_derivative hw hν (hg.deriv α t) (hb t),?_⟩
  simp only [slope,← realization_realize 0,map_smul]
  have hd := hg.smooth.continuous_deriv (by simp)
  exact (continuous_const.mul (hd.comp (continuous_const.add continuous_id))).smul
    continuous_const |>.continuousOn

end SingleControl.UniformPeriodic
