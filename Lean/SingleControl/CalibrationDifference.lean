module
public import SingleControl.CalibrationRotation
public import SingleControl.PulseFixedEstimate
public import SingleControl.PulsePhysicalLoad
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Difference of transported and nonlinear velocity terms -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 750000

variable {Γ Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C Δ : ℝ}

variable {dom : Domain Ω Γ} {Q : ι → ℝ → Scalar Ω}
  {L R : ι → ℝ → H Ω} {U : ℝ → H Ω} {d : ι → H Ω}
  {D : ℝ → X Ω →L[ℝ] ℝ} {t : ℝ} {u : ℝ → X Ω}
  {old moved incoming : ι → Scalar Ω}

variable {Y : ℝ → H Ω} {V : H Ω} {Z W : ℝ → Scalar Ω} {σ : ι → ℝ → ℝ}
open SingleControl.Pulse.Cartesian.Flux

private theorem vector_identity (a c b : ℝ) (u v y w : Vec) :
    (b • (a • w) + (a • v + c • (y+(u+v)))) + b • (c • w) -
      ((a+c) • (y + b • w) - a • y) = (a+c) • (u+v) - a • u := by
  simp only [add_smul,smul_add,smul_comm b a,smul_comm b c]
  abel

theorem difference_during (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (u v z : X Ω) (P Y V F G : H Ω) (q : Scalar Ω) (b : ℝ)
    (hF : ⇑F =ᵐ[volume.restrict Ω] fun x => curl Ω u x • (Y x + b • V x))
    (hG : ⇑G =ᵐ[volume.restrict Ω] fun x => curl Ω v x • Y x)
    (hV : ∀ᵐ x ∂volume.restrict Ω, ‖V x‖ ≤ C) (hc : 0 ≤ C)
    (hv : Valid dom q (curl Ω v) Y) (hp : curl Ω u = curl Ω v + q)
    (he : P = b • Flux.term (curl Ω v) V + Flux.residual dom q (curl Ω v) Y) :
    convectionForm l u u z - convectionForm l v v z =
      ⟪P + b • Flux.term q V - (F-G),testGradient z⟫_ℝ := by
  subst P
  have h₀ : val Ω v = recover dom (curl Ω v) := by
    change _ = val Ω (reconstruction dom.curl_bijective (curl Ω v))
    rw [reconstruction_curl]
  have h₁ : val Ω u = recover dom (curl Ω v + q) := by
    rw [← hp]
    change _ = val Ω (reconstruction dom.curl_bijective (curl Ω u))
    rw [reconstruction_curl]

  let x := curl Ω v
  let J := b • Flux.term x V + Flux.residual dom q x Y
  refine convection_difference dom l u v z _ ?_
  filter_upwards [hF,hG,hv.pointwise,(Flux.bounded q hc hV).1.ae,
    (Flux.bounded x hc hV).1.ae,Lp.coeFn_add x q,
    Lp.coeFn_add (recover dom x) (recover dom q),Lp.coeFn_smul b (Flux.term q V),
    Lp.coeFn_smul b (Flux.term x V),Lp.coeFn_add (b • Flux.term x V) (Flux.residual dom q x Y),
    Lp.coeFn_add J (b • Flux.term q V),Lp.coeFn_sub F G,
    Lp.coeFn_sub (J + b • Flux.term q V) (F-G)] with y hf hg hr hq hx ha hK h₂ h₃ h₄ h₅ h₆ h₇
  change (J + b • Flux.term q V - (F-G)) y = _
  rw [h₇,Pi.sub_apply,h₅,Pi.add_apply,h₆,Pi.sub_apply,hf,hg,h₂,Pi.smul_apply,hq]
  unfold J
  rw [h₄,Pi.add_apply,h₃,Pi.smul_apply,hx]
  unfold x at *
  rw [hr,h₁,h₀,hp,ha,Pi.add_apply,map_add,hK,Pi.add_apply]
  exact vector_identity _ _ _ _ _ _ _

end SingleControl.Calibration
