module
public import SingleControl.ListScalingData
import Boundary.ModeConstruction
import Mathlib.Tactic.Ring

/-! # Viscosity scaling in the full variational equation -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Scaling
open LocalizedBoundary LocalizedBoundary.Spatial Set MeasureTheory Filter
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {dom : Domain Ω Γ} {p : Densities c}
  {φ α : ℝ → ℝ} {Y : H Ω} {T ν K : ℝ} {l : VelocityInterpolation Ω K}


theorem convection (l : VelocityInterpolation Ω K) (ν : ℝ) (w z : X Ω) :
    convectionForm l (ν • w) (ν • w) z = ν^2 * convectionForm l w w z := by
  simp only [convectionForm,l.row_smul_left,l.row_smul_right,real_inner_smul_right,
    ← Finset.mul_sum]
  ring

theorem value (l : VelocityInterpolation Ω K) (f : Reset.Drive Ω T)
    (g : Lp (H1 Ω) 2 (time T)) (B : V Ω T →L[ℝ] Load Ω T) (w : V Ω T) (ν : ℝ) (z : X Ω) :
    ∀ᵐ r ∂time T, rhs l ν w (source (wallMap Ω T ν) f g + B w) r z =
      ⟪val Ω z,f r⟫_ℝ - ν * ⟪curl Ω z,curl Ω (w r)⟫_ℝ - convectionForm l (w r) (w r) z +
      ν * ⟪tangent Ω z,g r⟫_ℝ + B w r z := by
  filter_upwards [body_eq f,Lp.coeFn_add (body Ω T f) (wallMap Ω T ν g),
    Lp.coeFn_add (source (wallMap Ω T ν) f g) (B w),wallMap_ae ν g] with r hb hs ha hg
  simp only [rhs,Pi.add_apply,ha]
  simp only [source,Pi.add_apply,hs,hb,add_apply,velocityRHS_apply,Pi.zero_apply,inner_zero_right,hg]
  change _ + (⟪val Ω z,f r⟫_ℝ + _ + _) = _
  abel

variable {L L' : ℝ → Scalar Ω →L[ℝ] H Ω} {B : V Ω T →L[ℝ] Load Ω T}
  {B' : V Ω (ν*T) →L[ℝ] Load Ω (ν*T)}
  {w : V Ω T} {w' : V Ω (ν*T)}

private theorem multiply {s t : ℝ} (hs : t = ν*s)
    (hl : ∀ w₀ : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, L s w₀ x = w₀ x • (amplitude ν α s • Y) x)
    (hl' : ∀ w₀ : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, L' t w₀ x = w₀ x • (α t • Y) x)
    (q : Scalar Ω) : L s q = ν • L' t q := by
  subst t
  apply Lp.ext
  filter_upwards [hl q,hl' q,Lp.coeFn_smul ν (L' (ν*s) q),
    Lp.coeFn_smul (amplitude ν α s) Y,Lp.coeFn_smul (α (ν*s)) Y]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₃,Pi.smul_apply,h₂,h₄,h₅,Pi.smul_apply,Pi.smul_apply,amplitude,
      mul_smul,smul_comm (q x)]

private theorem tr_point {a b : X Ω} {M N : Scalar Ω →L[ℝ] H Ω} (z : X Ω)
    (ha : a = ν • b) (he : M (curl Ω b) = ν • N (curl Ω b)) :
    -⟪val Ω z,turnField Ω (M (curl Ω a))⟫_ℝ =
      ν^2 * -⟪val Ω z,turnField Ω (N (curl Ω b))⟫_ℝ := by
  rw [ha,map_smul,map_smul,he,map_smul,map_smul,real_inner_smul_right,real_inner_smul_right]
  ring


theorem transport (hν : 0 < ν) (hw : ⇑w =ᵐ[time T] fun t => ν • w' (ν*t))
    (hl : Multiplies T (fun t => amplitude ν α t • Y) L) (hb : Transported B L)
    (hl' : Multiplies (ν*T) (fun t => α t • Y) L') (hb' : Transported B' L')
    (z : X Ω) : ∀ᵐ t ∂time T, B w t z = ν^2 * B' w' (ν*t) z := by
  filter_upwards [hw,hl,hb w,(clock hν).ae hl',(clock hν).ae (hb' w')]
    with t ht h₁ h₂ h₃ h₄
  have he := multiply (ν := ν) (L := L) (L' := L') (Y := Y) (α := α) (s := t)
    rfl h₁ h₃ (curl Ω (w' (ν*t)))
  exact (h₂ z).trans ((tr_point (M := L t) (N := L' (ν*t)) z ht he).trans
    (congrArg (ν^2 * ·) (h₄ z).symm))

private theorem rhs_point (l : VelocityInterpolation Ω K) (z : X Ω)
    {a b : X Ω} {f f' : H Ω} {g g' : H1 Ω} {s s' : ℝ}
    (h₁ : f = ν^2 • f') (h₂ : g = ν • g') (h₃ : a = ν • b) (h₄ : s = ν^2 * s') :
    ⟪val Ω z,f⟫_ℝ - ν * ⟪curl Ω z,curl Ω a⟫_ℝ - convectionForm l a a z +
      ν * ⟪tangent Ω z,g⟫_ℝ + s =
    ν^2 * (⟪val Ω z,f'⟫_ℝ - 1 * ⟪curl Ω z,curl Ω b⟫_ℝ - convectionForm l b b z +
      1 * ⟪tangent Ω z,g'⟫_ℝ + s') := by
  have he : ⟪tangent Ω z,ν • g'⟫_ℝ = ν * ⟪tangent Ω z,g'⟫_ℝ :=
    real_inner_smul_right (tangent Ω z) g' ν
  rw [h₁,h₂,h₃,h₄,he,convection,map_smul,real_inner_smul_right,real_inner_smul_right]
  ring

theorem scaled_rhs (l : VelocityInterpolation Ω K) (hν : 0 < ν)
    {f : Reset.Drive Ω T} {f' : Reset.Drive Ω (ν*T)}
    {g : Lp (H1 Ω) 2 (time T)} {g' : Lp (H1 Ω) 2 (time (ν*T))}
    (hf : ⇑f =ᵐ[time T] fun t => ν^2 • f' (ν*t))
    (hg : ⇑g =ᵐ[time T] fun t => ν • g' (ν*t))
    (hw : ⇑w =ᵐ[time T] fun t => ν • w' (ν*t))
    (hl : Multiplies T (fun t => amplitude ν α t • Y) L) (hb : Transported B L)
    (hl' : Multiplies (ν*T) (fun t => α t • Y) L') (hb' : Transported B' L')
    (z : X Ω) :
    ∀ᵐ t ∂time T, rhs l ν w (source (wallMap Ω T ν) f g + B w) t z =
      ν^2 * rhs l 1 w' (source (wallMap Ω (ν*T) 1) f' g' + B' w') (ν*t) z := by
  filter_upwards [value l f g B w ν z,(clock hν).ae (value l f' g' B' w' 1 z),
    hf,hg,hw,transport hν hw hl hb hl' hb' z] with t ha ha' h₁ h₂ h₃ h₄
  exact ha.trans ((rhs_point l z h₁ h₂ h₃ h₄).trans (congrArg (ν^2 * ·) ha'.symm))

end SingleControl.Reflection.Scaling
