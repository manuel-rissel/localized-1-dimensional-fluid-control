module
public import SingleControl.CalibrationDifference
public import SingleControl.PulseFixedEstimate
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Removing the passive slot from the physical velocity equation -/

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

variable {F G : Load Ω T} {M N : ℝ → Scalar Ω →L[ℝ] H Ω}
  {v : ℝ → X Ω} {l : VelocityInterpolation Ω K}

theorem rate_formula (l : VelocityInterpolation Ω K) (F : Load Ω T)
    (M : ℝ → Scalar Ω →L[ℝ] H Ω) (u : ℝ → X Ω) (t : ℝ) (z : X Ω) :
    Mesh.rate l F M u t z =
      (0 - ⟪curl Ω z,curl Ω (u t)⟫_ℝ - convectionForm l (u t) (u t) z) +
      (F t z - ⟪M t (curl Ω (u t)),testGradient z⟫_ℝ) := by
  have h := velocityRHS_apply l 1 0 u t z
  rw [Pi.zero_apply,inner_zero_right,one_mul] at h
  rw [Mesh.rate,add_apply,h,gradient_pair]
  rfl

theorem rate_difference {q : Scalar Ω} {P A D : H Ω} (z : X Ω)
    (hw : TracePair q D (fun z => F t z-G t z))
    (hc : curl Ω (u t) = curl Ω (v t) + q)
    (hd : convectionForm l (u t) (u t) z - convectionForm l (v t) (v t) z =
      ⟪P + A - (M t (curl Ω (u t)) - N t (curl Ω (v t))),testGradient z⟫_ℝ) :
    Mesh.rate l F M u t z + ⟪A-D,testGradient z⟫_ℝ =
      Mesh.rate l G N v t z - ⟪P,testGradient z⟫_ℝ := by
  rw [rate_formula,rate_formula,inner_sub_left,gradient_pair D z]
  rw [inner_sub_left,inner_add_left,inner_sub_left] at hd
  have hm := hw z
  have he := congrArg (fun y => ⟪curl Ω z,y⟫_ℝ) hc
  rw [inner_add_right] at he
  linear_combination -hm - he - hd

end SingleControl.Calibration
