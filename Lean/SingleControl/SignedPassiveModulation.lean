module
public import SingleControl.SignedPassiveScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact variational equations with a frozen scalar modulation -/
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


theorem SlotPath.scaled_passive (q : SlotPath dom a b ρ e) (d : ℝ)
    (s : Slot) (he : s.stop = e) (hr : s.r = ρ) :
    PassiveFlux s (d • q.Q)
      (Calibration.signedDrift (-gamma b e ρ) a.Y₀ (d • q.Q) - d • q.D) := by
  have h₀ := q.passive_at s he hr
  have h : Calibration.signedDrift (-gamma b e ρ) a.Y₀ (d • q.Q) - d • q.D =
      d • (Calibration.signedDrift (-gamma b e ρ) a.Y₀ q.Q - q.D) := by
    rw [smul_sub]
    congr 1
    funext t
    rw [Calibration.signedDrift,Pi.smul_apply,a.field.term_eq a.represents,
      map_smul,smul_comm,Pi.smul_apply,Calibration.signedDrift,a.field.term_eq a.represents]
  rw [h]
  refine ⟨by rw [Pi.smul_apply,h₀.initial,smul_zero],?_,h₀.square.const_smul d⟩
  intro z t ht
  simp only [Pi.smul_apply,← smul_sub,intervalIntegral.integral_smul,
    real_inner_smul_right,h₀.motion z t ht]

theorem SlotPath.scaled_represents (q : SlotPath dom a b ρ e) (d : ℝ)
    (ht : t ∈ Flux.times e ρ) :
    ⇑((d • q.Q) t) =ᵐ[volume.restrict (interior A)] (d • q.W) t := by
  filter_upwards [q.represents _ ht,Lp.coeFn_smul d (q.Q t)] with x hx h
  rw [Pi.smul_apply,h,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,hx]

theorem SlotPath.scaled_gradient (q : SlotPath dom a b ρ e) (d : ℝ) :
    MemLp (d • q.D) 2 (volume.restrict (Flux.times e ρ)) :=
  q.diffusion.const_smul d

theorem scaled_support (hs : tsupport b ⊆ Ioo 0 1) (s : Slot) (d : ℝ) :
    Function.support (d • gamma b s.stop s.r) ⊆ s.window := by
  intro t ht
  apply (gamma_support hs s).1
  exact fun he => ht (by rw [Pi.smul_apply,he,smul_zero])

end SingleControl.Signed
