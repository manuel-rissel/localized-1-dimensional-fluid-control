module
public import SingleControl.CalibrationSigned
public import SingleControl.PulseFixedEstimate
public import SingleControl.PulsePhysicalLoad
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A rotational identity for differences of convective fluxes -/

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


private theorem rotational_pairing (a b u v : Vec) :
    (⟪a,u 0 • v⟫_ℝ + ⟪b,u 1 • v⟫_ℝ) - (⟪a,v 0 • u⟫_ℝ + ⟪b,v 1 • u⟫_ℝ) =
      ⟪v,turn ((a 1 - b 0) • u)⟫_ℝ := by
  simp [PiLp.inner_apply,Fin.sum_univ_two]
  ring

def rotational (u z : X Ω) (x : Plane) :=
  ⟪val Ω z x,turn (curl Ω u x • val Ω u x)⟫_ℝ

theorem rotational_integral (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (u z : X Ω) :
    IntegrableOn (rotational u z) Ω ∧
      (∫ x in Ω, rotational u z x) = convectionForm l u u z := by
  have hi (i : Fin 2) (w z : X Ω) :=
    L2.integrable_inner (𝕜 := ℝ) (u.val i.succ) (l.row i w z)
  have h₁ := (hi 0 u z).fun_add (hi 1 u z)
  have h₂ := (hi 0 z u).fun_add (hi 1 z u)
  have he : (fun x =>
      (⟪u.val (0 : Fin 2).succ x,l.row 0 u z x⟫_ℝ +
       ⟪u.val (1 : Fin 2).succ x,l.row 1 u z x⟫_ℝ) -
      (⟪u.val (0 : Fin 2).succ x,l.row 0 z u x⟫_ℝ +
       ⟪u.val (1 : Fin 2).succ x,l.row 1 z u x⟫_ℝ)) =ᵐ[volume.restrict Ω] rotational u z := by
    filter_upwards [l.row_ae 0 u z,l.row_ae 1 u z,l.row_ae 0 z u,l.row_ae 1 z u,
      (curl_agrees u (curl Ω u)).mpr rfl] with x h₀ h₁ h₂ h₃ hc
    rw [rotational,h₀,h₁,h₂,h₃,hc]
    exact rotational_pairing (u.val 1 x) (u.val 2 x) (val Ω u x) (val Ω z x)
  refine ⟨(h₁.sub h₂).congr he,?_⟩
  rw [← integral_congr_ae he,integral_sub h₁ h₂,
    integral_add (hi 0 u z) (hi 1 u z),integral_add (hi 0 z u) (hi 1 z u)]
  rw [dom.skew_transport l u u z,← add_zero (-convectionForm l u z u),
    ← l.convection_diagonal dom z u]
  simp only [convectionForm,neg_neg,← sub_eq_add_neg,Fin.sum_univ_two,L2.inner_def]

theorem convection_difference (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (u v z : X Ω) (P : H Ω)
    (hp : ⇑P =ᵐ[volume.restrict Ω] fun x =>
      curl Ω u x • val Ω u x - curl Ω v x • val Ω v x) :
    convectionForm l u u z - convectionForm l v v z = ⟪P,testGradient z⟫_ℝ := by
  rw [← (rotational_integral dom l u z).2,← (rotational_integral dom l v z).2,
    ← integral_sub (rotational_integral dom l u z).1 (rotational_integral dom l v z).1,
    gradient_pair,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [turnField_ae P,hp] with x hx he
  rw [hx,he,map_sub,inner_sub_right]
  rfl

end SingleControl.Calibration
