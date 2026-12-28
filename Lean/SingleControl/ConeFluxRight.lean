module
public import SingleControl.ConeBalance

/-! # Agreement with the strong vorticity equation -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 180000
open Planar.ArcControl
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {h : Domain Ω Γ}
  {T K ν M : ℝ} {l : VelocityInterpolation Ω K}
  {r : ℝ → Scalar Ω} {R Z P F : ℝ → H Ω} {w : V Ω T}
  {L : ℝ → Scalar Ω →L[ℝ] H Ω} {B : V Ω T →L[ℝ] Load Ω T}
  {f : Lp (H Ω) 2 (time T)} {g : Signals c T}

private theorem rotated_force (u F : H Ω) :
    ⟪u,turnField Ω (turnField Ω F)⟫_ℝ = -⟪u,F⟫_ℝ := by
  rw [pairing_turnField,turnField_inner,real_inner_comm F]

theorem WallGreen.total_flux (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (ν : ℝ) {v : X Ω} {ω : Scalar Ω} {D A b Y : H Ω} {q : BoundaryData c}
    (hg : WallGreen c ω D q) (hv : curl Ω v = ω)
    (ha : ∀ᵐ x ∂volume.restrict Ω, A x = ω x • (val Ω v x + Y x))
    (hb : ∀ᵐ x ∂volume.restrict Ω, b x = ω x • Y x)
    (F : H Ω) (z : X Ω) :
    -⟪val Ω z,turnField Ω (A-ν • D+turnField Ω F)⟫_ℝ =
      ⟪val Ω z,F⟫_ℝ - ν * ⟪curl Ω z,curl Ω v⟫_ℝ - convectionForm l v v z +
        ν * ⟪q,traceMap h c (tangent Ω z)⟫_ℝ + -⟪val Ω z,turnField Ω b⟫_ℝ := by
  have hp : ⇑(A-b) =ᵐ[volume.restrict Ω] fun x => curl Ω v x • val Ω v x := by
    filter_upwards [ha,hb,Lp.coeFn_sub A b] with x hx hy hz
    rw [hz,Pi.sub_apply,hx,hy,hv,smul_add,add_sub_cancel_right]
  rw [h.rotational_convection l v z _ hp,← hg.pair h z,hv,map_add,map_sub,map_sub,map_smul,
    inner_add_right,inner_sub_right,inner_sub_right,real_inner_smul_right,rotated_force]
  ring

def wallLoad (h : Domain Ω Γ) (ν : ℝ) (f : Lp (H Ω) 2 (time T)) (g : Signals c T) :=
  source (wallMap Ω T ν) f (wallSignal h c T g)

theorem wall_rhs (h : Domain Ω Γ) (l : VelocityInterpolation Ω K) (ν : ℝ)
    (f : Lp (H Ω) 2 (time T)) (g : Signals c T)
    (B : V Ω T →L[ℝ] Load Ω T) (w : V Ω T) (z : X Ω) :
    ∀ᵐ s ∂time T, rhs l ν w (wallLoad h ν f g+B w) s z =
      velocityRHS l ν f w s z + ν * ⟪g s,traceMap h c (tangent Ω z)⟫_ℝ + B w s z := by
  let a := wallSignal h c T g
  let A := wallMap Ω T ν
  filter_upwards [body_eq f,Lp.coeFn_add (body Ω T f) (A a),
    Lp.coeFn_add (source A f a) (B w),wallMap_ae ν a,wallSignal_ae h g] with s hb hs ha hm he
  have eq : A a s z = ν * ⟪g s,traceMap h c (tangent Ω z)⟫_ℝ := by
    refine (hm z).trans (congrArg (ν * ·) ((dual_eval (a s) z).symm.trans ?_))
    exact (congrArg (fun b => dualInput Ω b (tangent Ω z)) he).trans
      (insertion_eq h (g s) (tangent Ω z))
  change rhs l ν w (source A f a+B w) s z = _
  simp only [rhs,Pi.add_apply,ha]
  simp only [source,Pi.add_apply,hs,hb,add_apply,eq,
    velocityRHS_apply,Pi.zero_apply,inner_zero_right]
  change _ + (⟪val Ω z,f s⟫_ℝ + _ + _) = _
  abel
end SingleControl.Cone.Rough
