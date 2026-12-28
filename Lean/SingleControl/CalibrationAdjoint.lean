module
public import SingleControl.CalibrationCutGrid
public import SingleControl.CalibrationPrefix
public import Planar.WallData.Normal
public import SingleControl.PulseFixedEstimate
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Adjoint tests for a constant velocity multiplier -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 750000

variable {Γ Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C Δ : ℝ}

variable {dom : Domain Ω Γ} {M : Scalar Ω →L[ℝ] H Ω} {Y : H Ω}


def derivative (dom : Domain Ω Γ) (M : Scalar Ω →L[ℝ] H Ω) :
    Scalar Ω →L[ℝ] Scalar Ω :=
  M.adjoint.comp ((-(turnField Ω)).comp (recover dom))

theorem derivative_curl (dom : Domain Ω Γ) (M : Scalar Ω →L[ℝ] H Ω) (z : X Ω) :
    derivative dom M (curl Ω z) = M.adjoint (testGradient z) := by
  have he : recover dom (curl Ω z) = val Ω z := by
    change val Ω (reconstruction dom.curl_bijective (curl Ω z)) = _
    rw [reconstruction_curl]
  simp only [derivative,ContinuousLinearMap.comp_apply,he,neg_apply,testGradient]

theorem drift_test (dom : Domain Ω Γ) (M : Scalar Ω →L[ℝ] H Ω)
    (hM : ∀ u : Scalar Ω, ⇑(M u) =ᵐ[volume.restrict Ω] fun x => u x • Y x)
    (hc : 0 ≤ C) (hY : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ C)
    (u : Scalar Ω) (z : X Ω) (s : ℝ) :
    ⟪s • Flux.term u Y,testGradient z⟫_ℝ = s * ⟪u,derivative dom M (curl Ω z)⟫_ℝ := by
  have he : Flux.term u Y = M u := Lp.ext ((Flux.bounded u hc hY).1.ae.trans (hM u).symm)
  rw [derivative_curl,ContinuousLinearMap.adjoint_inner_right,he,real_inner_smul_left]

variable {L δ : ℝ} {A E : Set Plane} {f : Frame L} {dom : Domain (interior A) Γ}
  {M : Scalar (interior A) →L[ℝ] H (interior A)} {V : Plane → Plane}

theorem smooth_derivative (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hM : ∀ u : Scalar (interior A), ⇑(M u) =ᵐ[volume.restrict (interior A)] fun x => u x • vector (V x))
    {ξ : Plane → ℝ} (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hw : ∀ x ∈ frontier A, ξ x = 0)
    (d : Scalar (interior A)) (hd : ⇑d =ᵐ[volume.restrict (interior A)] fun x => fderiv ℝ ξ x (V x)) :
    derivative dom M (tube.laplaceTest (hξ.of_le (by simp))) = d := by
  have h₂ : ContDiff ℝ 2 ξ := hξ.of_le (by simp)
  obtain ⟨G,hG,hv⟩ := potential_weak dom (tube.laplaceTest h₂)
  have hu : ⇑(potentialMap dom (tube.laplaceTest h₂)) =ᵐ[volume.restrict (interior A)] ξ := by
    rw [tube.inverse_test dom h₂ hw]
    exact scalar_ae tube.compact h₂.continuous.continuousOn
  have hg := (hG.classical dom.isOpen dom.bounded hξ hu (laplace_continuous h₂)
    (scalar_ae tube.compact (laplace_continuous h₂).continuousOn)).1
  let a := tube.laplaceTest h₂
  have he : -turnField (interior A) (recover dom a) = G := by
    dsimp only [a]
    rw [hv]
    apply Lp.ext
    filter_upwards [turnField_ae G,turnField_ae (turnField (interior A) G),
      Lp.coeFn_neg (turnField (interior A) (turnField (interior A) G))] with x h₁ h₂ h₃
    rw [h₃,Pi.neg_apply,h₂,h₁]
    ext i
    fin_cases i <;> simp
  apply ext_inner_right ℝ
  intro w
  change ⟪M.adjoint (-turnField (interior A) (recover dom a)),w⟫_ℝ = _
  rw [he,ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hM w,hg,hd] with x hm hg hd
  rw [hm,hg,hd,real_inner_smul_right,real_inner_comm (vector (V x)),
    Planar.WallData.gradient_pair,Real.inner_apply,mul_comm]

end SingleControl.Calibration
