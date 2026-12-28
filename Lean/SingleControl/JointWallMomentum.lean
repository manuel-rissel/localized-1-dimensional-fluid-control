module
public import SingleControl.JointWallResidual

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Viscosity scaling of distributional Navier–Stokes momentum -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


open scoped InnerProductSpace
variable {ν : ℝ} {A : K → ℝ → ℝ}


theorem physical_momentum {u : ℝ → H1 Ω} (hν : 0 < ν) (hT : 0 < T)
    (hm : Momentum 1 (ν*T) U u (reduced ν F)) :
    Momentum ν T (fun t => ν • U (ν*t)) (fun t => ν • u (ν*t)) F := by
  intro ψ hψ hk hs hdiv χ hχ hc hi R
  obtain ⟨hχ',hc',hi',hd⟩ := slow_test hν hχ hc hi
  let P := fun t => Spatial.residual 1 (U t) (u t) (reduced ν F t) ψ (slow ν χ) t
  let G := fun t => ∫ x in Ω, P t x
  have he (t : ℝ) : R t =ᵐ[volume.restrict Ω] fun x => ν^2 * P (ν*t) x :=
    scaled_residual hν (U (ν*t)) (u (ν*t)) F ψ (hd t)
  obtain ⟨hsp,hint,hzero⟩ := hm ψ hψ hk hs hdiv (slow ν χ) hχ' hc' hi'
  have ht : IntegrableOn G (Ioo (ν*0) (ν*T)) := by rw [mul_zero]; exact hint
  have hz : (∫ t in Ioo 0 (ν*T), G t) = 0 := hzero
  have hg : (fun t => ∫ x in Ω, R t x) = fun t => ν^2 * G (ν*t) := by
    funext t
    exact (integral_congr_ae (he t)).trans (integral_const_mul _ _)
  refine ⟨?_,?_⟩
  · filter_upwards [(time_ae_zero hν).ae hsp] with t h
    exact ((show Integrable (P (ν*t)) (volume.restrict Ω) from h).const_mul _).congr
      (he t).symm
  rw [hg]
  refine ⟨(show Integrable (fun t => G (ν*t)) (volume.restrict (Ioo 0 T)) from
    time_integrable hν ht).const_mul _,?_⟩
  rw [integral_const_mul,sq,mul_assoc,time_integral hν hT.le,hz,mul_zero]

end SingleControl.JointWall
