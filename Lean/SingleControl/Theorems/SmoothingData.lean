module
public import SingleControl.Theorems.SmoothingRate
public import SingleControl.Theorems.CalibrationScalars
import Mathlib.Tactic.Positivity

/-! # One calibration constant for a bounded family of experiments -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {e : Wall L} {y z : Cone.Rough.BoundaryData c}
  {u r : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}
variable {X₀ : H (interior A)} {ρ : Lp ℝ 2 (time T)} {φ : ℝ → ℝ} {z₀ : Scalar (interior A)}
  {d η : ℝ} {B₁ : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

private theorem pair_norm {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (i : X →L[ℝ] Y)
    (y z : X) (R : ℝ) :
    ∃ S ≥ 0, ∀ u r : Lp ℝ 2 (time T), ‖u‖ ≤ R → ‖r‖ ≤ R →
      ‖lift T i (scaled y u + scaled z r)‖ ≤ S := by
  refine ⟨max 0 (‖lift T i‖ * (‖y‖*R+‖z‖*R)),le_max_left _ _,fun u r hu hr => ?_⟩
  exact (((lift T i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add
      ((scaled_norm y u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg y)))
      ((scaled_norm z r).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg z)))))
    (norm_nonneg (lift T i)))).trans (le_max_right _ _)

/-- Bound the trace of the target using only coefficient bounds and the fixed signals. -/
theorem target_norm (dom : Domain (interior A) Γ) (y z : Cone.Rough.BoundaryData c)
    (T R : ℝ) :
    ∃ S ≥ 0, ∀ u r : Lp ℝ 2 (time T), ‖u‖ ≤ R → ‖r‖ ≤ R →
      ‖wallSignal dom c T (scaled y u + scaled z r)‖ ≤ S :=
  pair_norm (T := T) (Y := H1 (interior A))
    (X := Cone.Rough.BoundaryData c) (insertion dom c) y z R

theorem packet_gap (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (y z : Cone.Rough.BoundaryData c) (u ρ : Lp ℝ 2 (time T))
    {d η D₀ G₀ R : ℝ} (hη : 0 ≤ η) (hd : |d| ≤ D₀ * η) (he : ‖e‖ ≤ G₀ * η)
    (hG : 0 ≤ G₀) (hr : ‖r‖ ≤ R) :
    ‖packetTrace tube dom (scaled y (u+d • ρ)+scaled z r) e r -
      wallSignal dom c T (scaled y u + scaled z r)‖ ≤
      (D₀ * ‖wallSignal dom c T (scaled y ρ)‖ + ‖fullInsertion tube dom‖ * G₀ * R) * η :=
  (packetTrace_rate tube dom y z u ρ r hd he).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (mul_nonneg (norm_nonneg (fullInsertion tube dom)) hG))) hη)

end SingleControl.Calibration
