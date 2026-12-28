module
public import Boundary.ScalarProduct
public import Boundary.RotationIdentity
public import Boundary.BalanceEquation

/-!
# Curl of the projected momentum equation

The scalar gradient is scaled by the square root of the eigenvalue.
The velocity mode is its normalized quarter-turn. Moving the rotation
onto the force keeps the datum in L² and avoids differentiating it.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial MeasureTheory
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {K : ℝ}

/-- Total vorticity flux in the weak equation with fixed external forcing. -/
def curlFlux (ν : ℝ) (u : X Ω) (G F : H Ω) : H Ω :=
  advect u (curl Ω u) - ν • G + turnField Ω F

/-- The curl coefficient of a tangent field in terms of the velocity mode. -/
theorem Domain.curl_coeff (h : Domain Ω Γ) (m : DirichletModes Ω) (i : m.ι) (v : X Ω) :
    ⟪m.e i,curl Ω v⟫_ℝ = (-Real.sqrt (m.l i)) * ⟪(m.velocity i).val,val Ω v⟫_ℝ :=
  (m.mode_coefficient h.isOpen (h2_of_smooth h.isOpen h.bounded h.smooth)
    h.curl_bijective i v).symm

private theorem grad_scale (m : DirichletModes Ω) (i : m.ι) :
    m.G i = Real.sqrt (m.l i) • (m.grad i).val := by
  change _ = Real.sqrt (m.l i) • ((Real.sqrt (m.l i))⁻¹ • m.G i)
  rw [smul_inv_smul₀ (Real.sqrt_pos_of_pos (m.pos i)).ne']

/-- Pairing the scalar flux with an eigenfunction gradient gives the
velocity equation multiplied by the curl normalization. -/
theorem Domain.mode_flux (h : Domain Ω Γ) (m : DirichletModes Ω) (l : VelocityInterpolation Ω K)
    (ν : ℝ) (u : ℝ → X Ω) (F : ℝ → H Ω) (t : ℝ) {G : H Ω}
    (hg : DirichletGraph (curl Ω (u t)) G) (i : m.ι) :
    ⟪m.G i,curlFlux ν (u t) G (F t)⟫_ℝ =
      (-Real.sqrt (m.l i)) * velocityRHS l ν F u t (h.modeJet m i) := by
  have hd : ⟪m.G i,G⟫_ℝ = Real.sqrt (m.l i) ^ 2 * ⟪m.e i,curl Ω (u t)⟫_ℝ := by
    rw [real_inner_comm G (m.G i),m.gradient_pairing hg i,Real.sq_sqrt (m.pos i).le,real_inner_comm]
  have hf : ⟪m.G i,turnField Ω (F t)⟫_ℝ =
      -(Real.sqrt (m.l i) * ⟪(m.velocity i).val,F t⟫_ℝ) := by
    rw [pairing_turnField,grad_scale m i,map_smul,real_inner_smul_right,real_inner_comm]
    rfl
  rw [curlFlux,inner_add_right,inner_sub_right,real_inner_smul_right,hd,hf,grad_scale m i,
    real_inner_smul_left,velocityRHS_apply,h.modeJet_val,h.modeJet_curl,real_inner_smul_left,
    h.rotational_mode l (u t) m i _ (advect_ae l (u t) hg)]
  ring

end LocalizedBoundary
