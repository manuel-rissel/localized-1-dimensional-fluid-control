module
public import SingleControl.Theorems.JointLimitPhysical
public import SingleControl.Theorems.SmoothingPhysical
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Physical trace estimates for simultaneous calibration -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace


open Planar.ArcControl

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {y : Cone.Rough.BoundaryData c}
  {u : Lp ℝ 2 (time T)} {Y : H (interior A)} {α : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {ι : Type} [Fintype ι] {z : ι → Cone.Rough.BoundaryData c} {e : ι → Wall L}
  {r : ι → Lp ℝ 2 (time T)} {β : ι → ℝ → ℝ}

private theorem sum_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (z : ι → X) (r : ι → Lp ℝ 2 (time T)) {R : ℝ} (hr : ∀ i, ‖r i‖ ≤ R) :
    ‖∑ i, scaled (z i) (r i)‖ ≤ ∑ i, ‖z i‖ * R :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (scaled_norm (z i) (r i)).trans (mul_le_mul_of_nonneg_left (hr i) (norm_nonneg _)))

private theorem target_sum_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (i : X →L[ℝ] Y)
    (y : X) (z : ι → X) (R : ℝ) :
    ∃ S ≥ 0, ∀ (u : Lp ℝ 2 (time T)) (r : ι → Lp ℝ 2 (time T)),
      ‖u‖ ≤ R → (∀ j, ‖r j‖ ≤ R) →
      ‖lift T i (scaled y u + ∑ j, scaled (z j) (r j))‖ ≤ S := by
  refine ⟨max 0 (‖lift T i‖ * (‖y‖*R + ∑ j, ‖z j‖ * R)),le_max_left _ _,
    fun u r hu hr => ?_⟩
  exact (((lift T i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add
      ((scaled_norm y u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg y)))
      (sum_bound z r hr))) (norm_nonneg (lift T i)))).trans (le_max_right _ _)

theorem list_target_norm (dom : Domain (interior A) Γ)
    (y : Cone.Rough.BoundaryData c) (z : ι → Cone.Rough.BoundaryData c) (T R : ℝ) :
    ∃ S ≥ 0, ∀ (u : Lp ℝ 2 (time T)) (r : ι → Lp ℝ 2 (time T)),
      ‖u‖ ≤ R → (∀ i, ‖r i‖ ≤ R) →
      ‖wallSignal dom c T (scaled y u + sumTrace z r)‖ ≤ S :=
  target_sum_bound (T := T) (Y := H1 (interior A)) (X := Cone.Rough.BoundaryData c)
    (insertion dom c) y z R

private theorem sum_correction {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : X →L[ℝ] Y)
    {η G R : ℝ} (hR : 0 ≤ R) {e : ι → X} (he : ∀ i, ‖e i‖ ≤ G*η)
    (r : ι → Lp ℝ 2 (time T)) (hr : ∀ i, ‖r i‖ ≤ R) :
    ‖∑ i, scaled (P (e i)) (r i)‖ ≤ Fintype.card ι * ‖P‖ * G * R * η := by
  refine (sum_bound (fun i => P (e i)) r hr).trans ?_
  have hh (i : ι) : ‖P (e i)‖*R ≤ ‖P‖*(G*η)*R :=
    mul_le_mul_of_nonneg_right ((P.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (he i) (norm_nonneg _))) hR
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

private theorem shifted_sum {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : X →L[ℝ] Y) (u v r : X) (f : Y)
    (d : ℝ) {u' : X} (h : u' = u + d • r) :
    P (u' + v) + f - P (u + v) = d • P r + f := by
  rw [h,map_add,map_add,map_smul,map_add]
  abel

private theorem shifted_rate_sum {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : X →L[ℝ] Y)
    (v : Lp Y 2 (time T)) {d η D G R : ℝ} (hR : 0 ≤ R)
    (hd : |d| ≤ D*η) {e : ι → X} (he : ∀ i, ‖e i‖ ≤ G*η)
    (r : ι → Lp ℝ 2 (time T)) (hr : ∀ i, ‖r i‖ ≤ R) :
    ‖d • v + ∑ i, scaled (P (e i)) (r i)‖ ≤
      (D * ‖v‖ + Fintype.card ι * ‖P‖ * G * R) * η := by
  refine (norm_add_le (d • v) _).trans ?_
  rw [add_mul,mul_right_comm D,norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    (sum_correction P hR he r hr)

theorem list_gap (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (y : Cone.Rough.BoundaryData c) (z : ι → Cone.Rough.BoundaryData c)
    (u ρ : Lp ℝ 2 (time T)) {d η D₀ G₀ R : ℝ}
    (hR : 0 ≤ R) (hd : |d| ≤ D₀ * η) (he : ∀ i, ‖e i‖ ≤ G₀ * η)
    (hr : ∀ i, ‖r i‖ ≤ R) :
    ‖listTrace tube dom (scaled y (u+d • ρ)+sumTrace z r) e r -
      wallSignal dom c T (scaled y u + sumTrace z r)‖ ≤
      (D₀ * ‖wallSignal dom c T (scaled y ρ)‖ +
        Fintype.card ι * ‖fullInsertion tube dom‖ * G₀ * R) * η := by
  have ha := shifted_sum (X := Signals c T) (Y := Lp (H1 (interior A)) 2 (time T))
    (wallSignal dom c T) (scaled y u) (sumTrace z r) (scaled y ρ)
    (∑ i, scaled (fullInsertion tube dom (e i)) (r i)) d (scaled_shift y u ρ d)
  exact (congrArg (‖·‖) ha).trans_le
    (shifted_rate_sum (fullInsertion tube dom) (wallSignal dom c T (scaled y ρ)) hR hd he r hr)

end SingleControl.Calibration
