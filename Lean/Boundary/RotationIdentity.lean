module
public import Boundary.EnergyFlow

/-!
# Rotational form of the convection term

Subtracting transport of the kinetic energy by the test field removes
the symmetric part of the velocity gradient. The resulting identity
uses only products of L² fields. For a rotated gradient test the two
quarter-turns cancel.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial MeasureTheory
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {K : ℝ}

private theorem rotational_pairing (a b u v : Vec) :
    (⟪a,u 0 • v⟫_ℝ + ⟪b,u 1 • v⟫_ℝ) - (⟪a,v 0 • u⟫_ℝ + ⟪b,v 1 • u⟫_ℝ) =
      ⟪v,turn ((a 1 - b 0) • u)⟫_ℝ := by
  simp [PiLp.inner_apply,Fin.sum_univ_two]
  ring

/-- When the vorticity flux belongs to L², its quarter-turn realizes
the nonlinear term on every tangent solenoidal test. -/
theorem Domain.rotational_convection (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (u v : X Ω) (P : H Ω)
    (hp : ⇑P =ᵐ[volume.restrict Ω] fun x => (curl Ω u) x • (val Ω u) x) :
    convectionForm l u u v = ⟪val Ω v, turnField Ω P⟫_ℝ := by
  calc
    _ = -convectionForm l u v u + convectionForm l v u u := by
      rw [h.skew_transport l u u v,l.convection_diagonal h v u,add_zero]
    _ = _ := by
      simp only [convectionForm,neg_neg,← sub_eq_add_neg,Fin.sum_univ_two,L2.inner_def]
      have hi (i : Fin 2) (w z : X Ω) :=
        L2.integrable_inner (𝕜 := ℝ) (u.val i.succ) (l.row i w z)
      rw [← integral_add (hi 0 u v) (hi 1 u v),← integral_add (hi 0 v u) (hi 1 v u),
        ← integral_sub ((hi 0 u v).fun_add (hi 1 u v)) ((hi 0 v u).fun_add (hi 1 v u))]
      apply integral_congr_ae
      filter_upwards [l.row_ae 0 u v,l.row_ae 1 u v,l.row_ae 0 v u,l.row_ae 1 v u,
        turnField_ae P,hp,(curl_agrees u (curl Ω u)).mpr rfl] with x h₀ h₁ h₂ h₃ ht hx hc
      rw [h₀,h₁,h₂,h₃,ht,hx,hc]
      exact rotational_pairing (u.val 1 x) (u.val 2 x) (val Ω u x) (val Ω v x)

/-- The nonlinear coefficient of a velocity mode is the flux pairing
with the corresponding normalized scalar gradient. -/
theorem Domain.rotational_mode (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (u : X Ω) (m : DirichletModes Ω) (i : m.ι) (P : H Ω)
    (hp : ⇑P =ᵐ[volume.restrict Ω] fun x => (curl Ω u) x • (val Ω u) x) :
    convectionForm l u u (h.modeJet m i) = ⟪(m.grad i).val,P⟫_ℝ := by
  rw [h.rotational_convection l u _ P hp,h.modeJet_val]
  exact turnField_inner _ _

end LocalizedBoundary
