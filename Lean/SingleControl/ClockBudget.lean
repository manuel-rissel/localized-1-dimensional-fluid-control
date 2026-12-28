module
public import SingleControl.ClockLevel
public import SingleControl.CalibrationMeasured
public import SingleControl.CalibrationUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Size of the applied force and the compensated velocity -/
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff
set_option maxHeartbeats 700000

variable {T a b h ρ R s t x κ γ : ℝ} {n : ℕ} {i j : Fin n}
  {σ : Fin n → Pulse.Slot} {f χ : ℝ → ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ} {I : Set ℝ}

open SingleControl.Signed (driftTrain wallTrain gamma gamma_smooth gamma_supported)
variable {d M : ℝ} {w : ℝ → ℝ} {am : Fin n → ℝ} {q : Pulse.Slot}
open Planar.ArcControl SingleControl.JointWall
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {g₀ g₁ g' : Signals c T} {L : Type} [TopologicalSpace L]
  {D : K → ℝ → ℝ}

open SingleControl.Calibration
variable {Y : H Ω} {j : Reset.Drive Ω T} {u : Lp ℝ 2 (time T)} {C H₀ : ℝ}

theorem channel_speed (hf : Continuous f) (hC : 0 ≤ C)
    (hc : ∀ t ∈ Icc 0 T, |f t| ≤ C) (hy : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ H₀)
    (h : C*H₀ ≤ M) : Velocity T M (fun t => f t • Y) := by
  refine ⟨(hf.smul continuous_const).aestronglyMeasurable,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  filter_upwards [hy,Lp.coeFn_smul (f t) Y] with x hx he
  rw [he,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (hc t ht) hx (norm_nonneg _) hC).trans h

theorem scalar_size (hu : ⇑u =ᵐ[time T] f) (hb : ∀ t ∈ Icc 0 T, |f t| ≤ C) :
    ‖u‖ ≤ Real.sqrt (volume.real (Icc (0:ℝ) T) * C^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [Lp.norm_sq_eq_integral_norm_sq]
  have ht : (∫ _t, C^2 ∂time T) = volume.real (Icc (0:ℝ) T) * C^2 := by
    simp [time,integral_const,Measure.real]
  rw [← ht]
  apply integral_mono_ae ((Lp.memLp u).integrable_norm_pow (by decide)) (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc,hu] with t ht' he
  rw [he,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb t ht') _

def wallCost (dom : Domain Ω Γ) (T C M : ℝ) (q₀ : Cone.Rough.BoundaryData c) :=
  ‖body Ω T‖ * M + ‖(wallMap Ω T 1).comp (wallSignal dom c T)‖ *
    (‖q₀‖ * Real.sqrt (volume.real (Icc (0:ℝ) T) * C^2))

theorem wall_size (dom : Domain Ω Γ) (hj : ‖j‖ ≤ M) (hu : ⇑u =ᵐ[time T] f)
    (hb : ∀ t ∈ Icc 0 T, |f t| ≤ C) :
    ‖Cone.Rough.wallLoad dom 1 j (scaled q₀ u)‖ ≤ wallCost dom T C M q₀ := by
  refine (norm_add_le (body Ω T j)
    ((wallMap Ω T 1).comp (wallSignal dom c T) (scaled q₀ u))).trans ?_
  exact add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left hj (norm_nonneg _)))
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
      ((scaled_norm q₀ u).trans (mul_le_mul_of_nonneg_left (scalar_size hu hb)
        (norm_nonneg _))) (norm_nonneg _)))

end SingleControl.Clock
