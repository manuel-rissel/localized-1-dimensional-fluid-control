module
public import SingleControl.JointWallTests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The area injection solves the variational wall equation -/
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


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


theorem injection_trace (dom : Domain Ω Γ) {V : H Ω} (h : LiftGraph q V ψ) :
    Planar.WallData.HasTrace dom ψ q V ∧ MemLp ⇑q 4 (volume.restrict Ω) := by
  obtain ⟨hs,r,D,hg,hr,hD⟩ := h
  have he : q - read dom hs.continuous = r := by
    apply Lp.ext
    filter_upwards [hr,Lp.coeFn_sub q (read dom hs.continuous),read_ae dom hs.continuous]
      with x hx hx' hy
    rw [hx',Pi.sub_apply,hx,hy,add_sub_cancel_right]
  have he' : V - read dom (smooth_gradient hs).continuous = D := by
    apply Lp.ext
    filter_upwards [hD,Lp.coeFn_sub V (read dom (smooth_gradient hs).continuous),
      read_ae dom (smooth_gradient hs).continuous] with x hx hx' hy
    rw [hx',Pi.sub_apply,hx,hy,add_sub_cancel_right]
  have hm : MemLp ψ 4 (volume.restrict Ω) :=
    hs.continuous.continuousOn.memLp_of_subset_isCompact
      dom.bounded.isCompact_closure dom.isOpen.measurableSet subset_closure
  exact ⟨⟨ψ,hs,fun _ _ => rfl,by rwa [he,he']⟩,(hg.memLp.add hm).ae_eq (hr.mono fun _ h => h.symm)⟩

theorem injection_flux (ho : OnWall c ψ) (hg : JointTrace c (ψ ∘ c.ξ) α g)
    (h : Vorticity dom d q F (fun t x => α t * ψ x) z' G) :
    StrongFlux dom 1 0 F g z' G := by
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  refine ⟨h.continuous,h.dissipation,?_,fun t => advect (Injection.velocity dom z' t)
    (curl Ω (Injection.velocity dom z' t)),?_,h.flux,h.equation⟩
  · filter_upwards [hg,h.gradient] with t ht ht'
    exact green_of_extension (injection_trace dom ht').1
      (fun x hx hx' => by rw [ho x hx hx',mul_zero]) ht
  filter_upwards [h.gradient] with t ht
  have hx : curl Ω (Injection.velocity dom z' t) = z' t := curl_reconstruction _ _
  rw [hx]
  filter_upwards [product_ae l (Injection.velocity dom z' t) (injection_trace dom ht).2,
    Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx hz
  rw [hx,Pi.zero_apply,hz,Pi.zero_apply,add_zero]
  rfl

end SingleControl.JointWall
