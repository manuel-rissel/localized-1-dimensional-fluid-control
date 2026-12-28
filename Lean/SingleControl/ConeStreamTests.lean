module
public import SingleControl.ConeTraceUnique
public import SingleControl.ConeVelocityTransport

/-! # The smooth stream tests in the rough variational equation -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 700000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

open Planar.ArcControl
variable {c : Arcs Ω Γ} {h : Domain Ω Γ} {f : Lp (H Ω) 2 (time T)} {g : Signals c T}
variable {Z : ℝ → H Ω} {L : ℝ → Scalar Ω →L[ℝ] H Ω}
  {ψ : Plane → ℝ} {z : X Ω}

/-- The transport operator is independent of the representatives or
multipliers used in its construction. -/
theorem Transported.unique {L' : ℝ → Scalar Ω →L[ℝ] H Ω}
    {B' : V Ω T →L[ℝ] Load Ω T}
    (ha : Transported B L) (hb : Transported B' L')
    (hl : Multiplies T Z L) (hl' : Multiplies T Z L') : B = B' := by
  refine ContinuousLinearMap.ext fun w => Lp.ext ?_
  filter_upwards [ha w,hb w,hl,hl'] with r hr hr' he he'
  have eq : L r (curl Ω (w r)) = L' r (curl Ω (w r)) := by
    apply Lp.ext
    filter_upwards [he (curl Ω (w r)),he' (curl Ω (w r))] with y hy hy'
      using hy.trans hy'.symm
  refine ContinuousLinearMap.ext fun z => ?_
  exact (hr z).trans ((congrArg (fun y => -⟪val Ω z,turnField Ω y⟫_ℝ) eq).trans
    (hr' z).symm)

private theorem rotate_point (r s : Vec) : ⟪turn r,turn s⟫_ℝ = ⟪r,s⟫_ℝ := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,add_comm]

theorem Transported.stream (ht : Transported B L)
    (hl : Multiplies T Z L) (w : V Ω T)
    (hz : ⇑(val Ω z) =ᵐ[volume.restrict Ω] turn ∘ gradient ψ) :
    ∀ᵐ t ∂time T, B w t z =
      -∫ y in Ω, ⟪gradient ψ y, curl Ω (w t) y • Z t y⟫_ℝ := by
  filter_upwards [ht w,hl] with t ha hb
  refine (ha z).trans (congrArg Neg.neg ?_)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz,hb (curl Ω (w t)),turnField_ae (L t (curl Ω (w t)))]
    with y hy hy' ht'
  rw [hy,ht',hy',Function.comp_apply,rotate_point]

/-- The integrated equation at a smooth stream test. Both the boundary
and transport terms are expressed in the original coordinates. -/
theorem ArcPath.stream (a : ArcPath h l ν x B f g w U)
    (ht : Transported B L) (hl : Multiplies T Z L)
    (t : ℝ) (hs : t ∈ Icc 0 T) (hψ : ContDiff ℝ ∞ ψ)
    (hz : ⇑(val Ω z) =ᵐ[volume.restrict Ω] turn ∘ gradient ψ) :
    ⟪val Ω z,U t⟫_ℝ = ⟪val Ω z,x⟫_ℝ +
      ∫ r in (0:ℝ)..t, velocityRHS l ν f w r z +
        ν * (∫ y in Planar.ArcControl.region c, g r y * normalDerivative c ψ y) -
        (∫ y in Ω, ⟪gradient ψ y, curl Ω (w r) y • Z r y⟫_ℝ) := by
  have he := a.smooth_equation t hs z (turn.contDiff.comp (smooth_gradient hψ)) hz
  refine he.trans (congrArg (⟪val Ω z,x⟫_ℝ + ·) (interval_congr ?_ hs))
  filter_upwards [ht.stream hl w hz] with r hr
  have eq := congrArg (fun q : ℝ → ℝ =>
    velocityRHS l ν f w r z + ν * (∫ y in Planar.ArcControl.region c, g r y * q y))
    (tau_turned c ψ)
  exact congrArg₂ (· + ·) eq hr
end SingleControl.Cone.Rough
