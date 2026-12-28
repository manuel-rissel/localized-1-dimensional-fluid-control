module
public import SingleControl.PressureTime
public import SingleControl.MotionUniqueBalance

/-! # Curl-free momentum residual in rotational form -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {D : Set Vec}

variable {ν T : ℝ} {U A F : ℝ → H Ω}
local notation "τ" => volume.restrict (Ioo (0:ℝ) T)

/-- On a vorticity solution A = ω u - ν ∇ω + J F. The residual is
F − uₜ + ν J ∇ω − ω J u, the gradient of the total pressure. -/
def rotational (T : ℝ) (U A : ℝ → H Ω) : TimeTest T →L[ℝ] H Ω :=
  (regular T U).comp (testDeriv T) - (turnField Ω).comp (regular T A)

theorem rotational_apply (hU : LocallyIntegrableOn U (interval T) τ)
    (ha : LocallyIntegrableOn A (interval T) τ) (χ : TimeTest T) :
    rotational T U A χ = (∫ t in Ioo 0 T, deriv χ t • U t) -
      turnField Ω (∫ t in Ioo 0 T, χ t • A t) := by
  change regular T U (testDeriv T χ) - turnField Ω (regular T A χ) = _
  simp only [regular_apply hU,regular_apply ha,deriv_apply]

theorem rotational_closed (hU : LocallyIntegrableOn U (interval T) τ)
    (ha : LocallyIntegrableOn A (interval T) τ) (χ : TimeTest T)
    (h : ∀ q : TestSpace Ω, (∫ t in Ioo 0 T, deriv χ t * ⟪testGrad Ω q,turnField Ω (U t)⟫_ℝ +
       χ t * ⟪testGrad Ω q,A t⟫_ℝ) = 0) : Closed (rotational T U A χ) := by
  intro q
  let v := testGrad Ω q
  let w := turnField Ω v
  have h₁ := (testDeriv T χ).integrable_smul hU
  have h₂ := χ.integrable_smul ha
  simp only [deriv_apply] at h₁
  rw [rotational_apply hU ha,inner_sub_left,turnField_inner,
    real_inner_comm (turnField Ω _) _,real_inner_comm (testGrad Ω q) _]
  change (innerSL ℝ w) (∫ t in Ioo 0 T, deriv χ t • U t) -
    (innerSL ℝ v) (∫ t in Ioo 0 T, χ t • A t) = 0
  rw [← (innerSL ℝ w).integral_comp_comm h₁,← (innerSL ℝ v).integral_comp_comm h₂,
    ← integral_sub ((innerSL ℝ w).integrable_comp h₁) ((innerSL ℝ v).integrable_comp h₂)]
  conv_rhs => rw [← neg_zero,← h q,← integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  change ⟪turnField Ω v,deriv χ t • U t⟫_ℝ - ⟪v,χ t • A t⟫_ℝ =
    -(deriv χ t * ⟪v,turnField Ω (U t)⟫_ℝ + χ t * ⟪v,A t⟫_ℝ)
  rw [real_inner_smul_right,real_inner_smul_right,pairing_turnField,real_inner_comm _ (U t),
    mul_neg,neg_add_rev,neg_neg]
  abel

end SingleControl.Pressure

