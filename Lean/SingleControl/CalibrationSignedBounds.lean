module
public import SingleControl.CalibrationSigned
public import SingleControl.PulseFixedEstimate
public import SingleControl.PulseLedger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Nonzero-mean signed slot estimates -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 750000

open SingleControl.Pulse.Cartesian.Flux

variable {A Γ : Set Plane} {D S B C h : ℝ} {s : Slot} {b : ℝ → ℝ}
  {dom : Domain (interior A) Γ} {P z : ℝ → Scalar (interior A)}
  {Y : ℝ → H (interior A)} {W : H (interior A)}

local notation "τ" => volume.restrict (times s.stop s.r)

theorem signed_bound (hb : Continuous b) (h : Flux.Bounds dom P z Y s.r s.stop S D)
    (hB : 0 ≤ B) (hW : ∀ᵐ x ∂volume.restrict (interior A), ‖W x‖ ≤ B)
    (hZ : AEStronglyMeasurable z τ) (hz : ∀ᵐ t ∂τ, ‖z t‖ ≤ S) :
    Integrable (signedTotal dom b W P z Y) τ ∧
    (∫ t, ‖signedTotal dom b W P z Y t‖ ∂τ) ≤
      B*S*(∫ t, ‖b t‖ ∂τ) + D*(1+S)*s.r*√√s.r := by
  let F := fun t => b t • term (z t) W
  have ht : AEStronglyMeasurable F τ :=
    hb.aestronglyMeasurable.smul
      (Flux.measurable aestronglyMeasurable_const hZ
        (Eventually.of_forall (fun t => (Flux.bounded (z t) hB hW).1)))
  have he : ∀ᵐ t ∂τ, ‖F t‖ ≤ B*S*‖b t‖ := by
    filter_upwards [hz] with t h'
    unfold F
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((Flux.bounded (z t) hB hW).2.trans
      (mul_le_mul_of_nonneg_left h' hB)) (norm_nonneg _)
  have hi : Integrable (fun t => B*S*‖b t‖) τ :=
    (hb.norm.integrableOn_Icc).const_mul _
  have hf := hi.mono' ht he
  have hh := integral_mono_ae hf.norm hi he
  rw [integral_const_mul] at hh
  exact ⟨hf.add h.first,(sum_first hf h.first).trans (add_le_add hh h.firstBound)⟩


theorem signed_square (hb : Continuous b) (h : Flux.Bounds dom P z Y s.r s.stop S D)
    (hC : 0 ≤ C) (hW : ∀ᵐ x ∂volume.restrict (interior A), ‖W x‖ ≤ C)
    (hZ : AEStronglyMeasurable z τ) (hz : ∀ᵐ t ∂τ, ‖z t‖ ≤ S)
    (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hp : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume.restrict (interior A), ‖recover dom (P t) x‖ ≤ B) :
    MemLp (signedTotal dom b W P z Y) 2 τ := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hb.continuousOn (s := times s.stop s.r))
  let F := fun t => signedTotal dom b W P z Y t - extra dom (P t) (z t) (Y t)
  have hm : AEStronglyMeasurable F τ :=
    (signed_bound hb h hC hW hZ hz).1.aestronglyMeasurable.sub h.square.aestronglyMeasurable
  have he : ∀ᵐ t ∂τ, ‖F t‖ ≤ |K| *(C*S) + B*S := by
    filter_upwards [hp,hz,ae_restrict_mem measurableSet_Icc] with t ht h' hs
    unfold F signedTotal signedDrift Flux.residual
    rw [← add_assoc,add_sub_cancel_right]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((Flux.bounded _ hB ht).2.trans
      (mul_le_mul_of_nonneg_left h' hB)))
    rw [norm_smul]
    exact mul_le_mul ((hK t hs).trans (le_abs_self _)) ((Flux.bounded _ hC hW).2.trans
      (mul_le_mul_of_nonneg_left h' hC)) (norm_nonneg _) (abs_nonneg _)
  have hf := (small_time s.pos (by positivity) hm he).1
  have hf' := hf.add h.square
  change MemLp ((signedTotal dom b W P z Y - _) + _) 2 τ at hf'
  rwa [sub_add_cancel] at hf'


theorem signed_first (hb : Continuous b) (hw : Flux.Bounds dom P z Y s.r s.stop S C)
    (hc : 0 ≤ C) (hW : ∀ᵐ x ∂volume.restrict (interior A), ‖W x‖ ≤ C)
    (hZ : AEStronglyMeasurable z τ) (hz : ∀ᵐ t ∂τ, ‖z t‖ ≤ S) (hs : 0 ≤ S)
    (hq : 0 < h) (hd : s.r ≤ C*h) (he : C*h ≤ 1) (hm : (∫ t, ‖b t‖ ∂τ) ≤ C*h) :
    (∫ t, ‖signedTotal dom b W P z Y t‖ ∂τ) ≤ 2*C^2*h*(1+S) := by
  have hv := signed_bound hb hw hc hW hZ hz
  have hr : √√s.r ≤ 1 :=
    (sqrt_le_sqrt (sqrt_le_sqrt (hd.trans he))).trans_eq (by simp)
  have ha := mul_le_mul_of_nonneg_left hm (show 0 ≤ C*S by positivity)
  have hb := mul_le_mul_of_nonneg_left hd (show 0 ≤ C*(1+S) by positivity)
  have ht := mul_le_of_le_one_right
    (show 0 ≤ C*(1+S)*s.r by have := s.pos; positivity) hr
  exact hv.2.trans ((add_le_add ha (ht.trans hb)).trans (by
    linarith [mul_nonneg (sq_nonneg C) hq.le]))

end SingleControl.Calibration
