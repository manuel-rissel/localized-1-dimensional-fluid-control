module
public import SingleControl.SignedPassiveTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weak flux for the negative drift on an arbitrary translated interval -/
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


theorem heat_flux (d : Heater a b ρ) (h : Domain (interior A) Γ)
    (hb : ContDiff ℝ ∞ b) (hr : 0 < ρ) (e : ℝ) :
    let F := Calibration.signedDrift (-gamma b e ρ) a.Y₀ (heatQ h d e) - heatD h d e
    IntervalFlux (e-ρ^2) e (heatQ h d e) F ∧
      MemLp F 2 (volume.restrict (Flux.times e ρ)) := by
  let F := Calibration.signedDrift (-gamma b e ρ) a.Y₀ (heatQ h d e) - heatD h d e
  have hc : ContinuousOn F (Flux.times e ρ) := by
    have he : Calibration.signedDrift (-gamma b e ρ) a.Y₀ (heatQ h d e) =
        fun t => -gamma b e ρ t • a.M (heatQ h d e t) :=
      funext fun t => congrArg (-gamma b e ρ t • ·) (a.field.term_eq a.represents _)
    unfold F
    rw [he]
    exact ((gamma_smooth hb e ρ).continuous.neg.continuousOn.smul
      (a.M.continuous.comp_continuousOn (heatQ_cont d h e hb))).sub (heatD_cont d h e hb)
  refine ⟨interval_flux (heatQ_cont d h e hb) hc ?_,hc.memLp_of_subset_isCompact
    isCompact_Icc measurableSet_Icc (Subset.refl _)⟩
  intro t ht q
  have hu := elapsed_mem' ht
  let u := t - (e-ρ^2)
  have hd : HasDerivAt (d.state h a.smooth)
      (d.p.v u + deriv (signal b 1 ρ) u • read h a.smooth.continuous) u :=
    (d.p.time _ hu).add ((((prep_smooth hb ρ).differentiable (by simp) u).hasDerivAt).smul_const _)
  have hv := (innerSL ℝ q.val).hasFDerivAt.comp_hasDerivAt t
    (hd.scomp t ((hasDerivAt_id' t).sub_const (e-ρ^2)))
  refine hv.congr_deriv ?_
  rw [one_smul,innerSL_apply_apply,d.test_rate h a.smooth (reverse_field a.field)
    (Ioo_subset_Icc_self hu) q,gamma_shift hr,Pi.sub_apply,Calibration.signedDrift,
    a.field.term_eq a.represents,Pi.neg_apply,neg_apply,smul_neg,neg_smul]
  rfl

end SingleControl.Signed
