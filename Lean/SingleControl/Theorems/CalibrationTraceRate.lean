module
public import SingleControl.Theorems.CalibrationTrace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The persistent compensation and the trace-dual error -/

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

def packetTrace (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (g : Signals c T) (e : Wall L) (r : Lp ℝ 2 (time T)) : Lp (H1 (interior A)) 2 (time T) :=
  wallSignal dom c T g + scaled (fullInsertion tube dom e) r

theorem packetTrace_input (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (g : Signals c T) (e : Wall L) (r : Lp ℝ 2 (time T)) :
    TraceInput (interior A) T (packetTrace tube dom g e r) := by
  filter_upwards [wallSignal_trace dom g,fullInsertion_signal tube dom e r,
    Lp.coeFn_add (wallSignal dom c T g) (scaled (fullInsertion tube dom e) r)]
    with t hg he ht
  rw [packetTrace,ht,Pi.add_apply,map_add]
  exact (Cone.Rough.Wall (interior A)).add_mem hg he

private theorem add_load {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : Y) (A : X →L[ℝ] Y)
    (u v : X) {e : Y} (h : A v = e) : F + A (u+v) = F + A u + e := by
  rw [map_add,h,add_assoc]

theorem packetTrace_force (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (j : Reset.Drive (interior A) T) (g : Signals c T) (e : Wall L) (r : Lp ℝ 2 (time T)) :
    source (wallMap (interior A) T 1) j (packetTrace tube dom g e r) =
      Cone.Rough.wallLoad dom 1 j g + errorLoad tube dom e r := by
  exact add_load (body (interior A) T j) (wallMap (interior A) T 1) (wallSignal dom c T g)
    _ (fullInsertion_map tube dom e r)

theorem scaled_shift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (u ρ : Lp ℝ 2 (time T)) (d : ℝ) :
    scaled x (u + d • ρ) = scaled x u + d • scaled x ρ := by
  let H := (ContinuousLinearMap.toSpanSingleton ℝ x).compLpL 2 (time T)
  change H (u+d • ρ) = H u + d • H ρ
  rw [map_add,map_smul]

private theorem shifted_error {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y)
    (u v r : X) {u' : X} (e : Y) (d : ℝ) (h : u' = u + d • r) :
    A (u'+v) + e - A (u+v) = d • A r + e := by
  rw [h,add_right_comm u,map_add A,map_smul,add_assoc,add_sub_cancel_left]

theorem packetTrace_error (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (y z : Cone.Rough.BoundaryData c) (u ρ r : Lp ℝ 2 (time T)) (d : ℝ) (e : Wall L) :
    packetTrace tube dom (scaled y (u+d • ρ)+scaled z r) e r -
      wallSignal dom c T (scaled y u + scaled z r) =
      d • wallSignal dom c T (scaled y ρ) + scaled (fullInsertion tube dom e) r := by
  have he := shifted_error (X := Signals c T) (Y := Lp (H1 (interior A)) 2 (time T))
    (u' := scaled y (u+d • ρ)) (wallSignal dom c T) (scaled y u) (scaled z r) (scaled y ρ)
    (scaled (fullInsertion tube dom e) r) d (scaled_shift y u ρ d)
  exact he

private theorem shifted_rate {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (v : Lp Y 2 (time T)) (A : X →L[ℝ] Y)
    (r : Lp ℝ 2 (time T)) {e : X} {d η C₁ C₂ : ℝ} (hd : |d| ≤ C₁ * η) (he : ‖e‖ ≤ C₂ * η) :
    ‖d • v + scaled (A e) r‖ ≤ (C₁ * ‖v‖ + ‖A‖ * C₂ * ‖r‖) * η := by
  refine (norm_add_le (d • v) (scaled (A e) r)).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have h₁ := mul_le_mul_of_nonneg_right hd (norm_nonneg v)
  have h₂ := (scaled_norm (A e) r).trans (mul_le_mul_of_nonneg_right
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))) (norm_nonneg _))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The trace is measured before applying the equation's wall operator.
The first term persists after the mesh limit. -/
theorem packetTrace_rate (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (y z : Cone.Rough.BoundaryData c) (u ρ r : Lp ℝ 2 (time T))
    {d η C₁ C₂ : ℝ} (hd : |d| ≤ C₁ * η) (he : ‖e‖ ≤ C₂ * η) :
    ‖packetTrace tube dom (scaled y (u+d • ρ)+scaled z r) e r -
      wallSignal dom c T (scaled y u + scaled z r)‖ ≤
      (C₁ * ‖wallSignal dom c T (scaled y ρ)‖ + ‖fullInsertion tube dom‖ * C₂ * ‖r‖) * η := by
  exact (congrArg (‖·‖) (packetTrace_error tube dom y z u ρ r d e)).trans_le
    (shifted_rate (wallSignal dom c T (scaled y ρ)) (fullInsertion tube dom) r hd he)

end SingleControl.Calibration
