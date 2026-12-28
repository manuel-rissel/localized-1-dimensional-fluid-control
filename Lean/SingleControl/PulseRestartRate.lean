module
public import SingleControl.AppendixWallBalance
public import SingleControl.MeshCons
public import SingleControl.CalibrationRate

/-! # The velocity equation on an uninterrupted time interval -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.AppendixWall SingleControl.Mesh
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {v : H1 Ω} {s : Switched.Stream}
  {a b T K C : ℝ} {l : VelocityInterpolation Ω K} {D : Load Ω T}
  {F : ℝ → H Ω} {α : ℝ → ℝ} {g : ℝ → Plane → ℝ}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {x y : Scalar Ω} {n : ℕ}


/-- Evaluate the full velocity equation using the scalar flux, including
the boundary contribution, on the original time axis. -/
theorem rate_identity (l : VelocityInterpolation Ω K) (D : Load Ω T)
    (M : ℝ → Scalar Ω →L[ℝ] H Ω) (u : ℝ → X Ω) (t : ℝ)
    {q : Scalar Ω} {Z P R f : H Ω} (hv : u t = reconstruction dom.curl_bijective q)
    (hb : 0 ≤ C) (hz : ∀ᵐ x ∂volume.restrict Ω, ‖Z x‖ ≤ C)
    (hp : ∀ᵐ x ∂volume.restrict Ω, P x = q x • (recover dom q x + Z x))
    (hm : ∀ᵐ x ∂volume.restrict Ω, M t q x = q x • Z x)
    (hd : ∀ z, D t z = ⟪val Ω z,f⟫_ℝ +
      (⟪val Ω z,turnField Ω R⟫_ℝ + ⟪curl Ω z,q⟫_ℝ)) :
    rate l D M u t = -testPair (val Ω) (turnField Ω (P - R + turnField Ω f)) := by
  have h : Flux.Advects dom q Z 0 0 P := by
    filter_upwards [hp] with x hx
    rwa [zero_smul,add_zero]
  have hm' : M t q = Flux.term q Z :=
    Lp.ext (Filter.EventuallyEq.trans hm (Flux.bounded q hb hz).1.ae.symm)
  have hu : val Ω (u t) = recover dom q := by rw [hv]; rfl
  have hq : curl Ω (u t) = q := by rw [hv,curl_reconstruction]
  ext z
  rw [Calibration.rate_formula,hq,hm',hd]
  change _ = -⟪val Ω z,turnField Ω (P - R + turnField Ω f)⟫_ℝ
  rw [← gradient_pair (P - R + turnField Ω f) z,inner_add_left,inner_sub_left,h.convection l hz hb hu,force_pair,
    gradient_pair R z]
  abel

end SingleControl.PulseRestart
