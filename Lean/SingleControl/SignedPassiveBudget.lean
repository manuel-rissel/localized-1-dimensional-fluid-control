module
public import SingleControl.SignedPassive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Support and exact signed mass for preparation amplitudes -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Cone.Passive
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {Y₀ : H Ω} {L δ ρ e t : ℝ} {b ψ φ : ℝ → ℝ}
  {A E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ} {p : Densities c}
  {dom : Domain (interior A) Γ} {a : Setup f c p ψ}


variable {s : Slot}

theorem gamma_supported (hs : tsupport b ⊆ Ioo 0 1) (s : Slot) :
    tsupport (gamma b s.stop s.r) ⊆ s.window := by
  intro t ht
  have hc : Continuous s.phase :=
    continuous_const.add ((continuous_id.sub continuous_const).div_const _)
  have he : gamma b s.stop s.r = (b ∘ s.phase) * fun _ => s.r⁻¹ := by
    funext t
    rw [gamma,div_eq_mul_inv]
    rfl
  rw [he] at ht
  exact (s.phase_mem t).mp (hs (tsupport_comp_subset_preimage b hc
    (tsupport_mul_subset_left ht)))

theorem gamma_support (hs : tsupport b ⊆ Ioo 0 1) (s : Slot) :
    Function.support (gamma b s.stop s.r) ⊆ s.window ∧
      Function.support (-gamma b s.stop s.r) ⊆ s.window := by
  have h : Function.support (gamma b s.stop s.r) ⊆ s.window :=
    (subset_tsupport _).trans (gamma_supported hs s)
  exact ⟨h,by simpa only [Function.support_neg] using h⟩

theorem gamma_integral (b : ℝ → ℝ) (e : ℝ) (hr : 0 < ρ) :
    (∫ t in Flux.times e ρ, gamma b e ρ t) = ρ * (∫ t in (0:ℝ)..1, b t) := by
  rw [Flux.times,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (sub_le_self _ (sq_nonneg _))]
  unfold gamma Cylinder.phase
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun v : ℝ => b (1+v/ρ^2)) e,
    intervalIntegral.integral_comp_div (fun w : ℝ => b (1+w)) (pow_ne_zero 2 hr.ne'),
    intervalIntegral.integral_comp_add_left b 1,smul_eq_mul]
  rw [show 1+(e-ρ^2-e)/ρ^2 = 0 by field_simp; ring,
    show 1+(e-e)/ρ^2 = 1 by ring]
  field_simp

theorem gamma_budget (b : ℝ → ℝ) (e : ℝ) (hr : 0 < ρ) :
    (∫ t in Flux.times e ρ, ‖(-gamma b e ρ) t‖) = ρ * Pulse.mass b := by
  simpa only [gamma,Pulse.mass,Pi.neg_apply,norm_neg,norm_div,Real.norm_eq_abs,
    abs_of_pos hr] using gamma_integral (fun t => ‖b t‖) e hr

end SingleControl.Signed
