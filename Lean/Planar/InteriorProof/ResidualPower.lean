module

public import Planar.InteriorProof.TransportEnergy

/-! # Instantaneous error bound at an arbitrary passage scale -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {ν h : ℝ} (dom : Domain Ω Γ)

theorem viscosity_bound (hν : 0 < ν) (D F : H Ω) :
    2 * (⟪D, turnField Ω F⟫_ℝ - ν * ‖D‖^2) ≤ (1/ν) * ‖F‖^2 := by
  have he := (le_abs_self _).trans (abs_real_inner_le_norm D (turnField Ω F))
  rw [turnField_norm] at he
  apply le_of_mul_le_mul_left _ hν
  rw [← mul_assoc ν _ (‖F‖^2), mul_one_div_cancel hν.ne', one_mul]
  linarith only [mul_le_mul_of_nonneg_left he hν.le, sq_nonneg (ν * ‖D‖ - ‖F‖),
    sq_nonneg (ν * ‖D‖)]

theorem transport_bound (hh : 0 < h) (C : Scalar Ω →L[ℝ] Scalar Ω)
    (e r : Scalar Ω) :
    2 * (⟪e,r⟫_ℝ - ⟪e,C e⟫_ℝ) ≤
    ((2 * ‖h • C‖ + 1) / h) * ‖e‖^2 + ‖h • r‖^2 / h := by
  have he := (le_abs_self _).trans (abs_real_inner_le_norm e r)
  have hc := ((neg_le_abs _).trans (abs_real_inner_le_norm e (C e))).trans
    (mul_le_mul_of_nonneg_left (C.le_opNorm e) (norm_nonneg _))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hh.le]
  apply le_of_mul_le_mul_left _ hh
  rw [mul_add, ← mul_assoc h _ (‖e‖^2), mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne']
  linarith only [mul_le_mul_of_nonneg_left he hh.le,
    mul_le_mul_of_nonneg_left hc hh.le, sq_nonneg (‖e‖-h*‖r‖)]

/-- The curl of the unforced vector field minus the proposed velocity in
vorticity space. The background body force is estimated separately. -/
def residual (ν : ℝ) (q : TestSpace Ω) (r : Scalar Ω) :=
  ν • lap q - coupling dom q q.val - r

/-- Testing against the difference eliminates advection of the error. This
identity retains the Laplacian of the large prescribed motion. -/
theorem power_identity (ν : ℝ) (q : TestSpace Ω) (r : Scalar Ω)
    (u : X Ω) (G F : H Ω) (hu : DirichletGraph (curl Ω u) G) :
    ⟪G-testGrad Ω q, curlFlux ν u G F -
        turnField Ω (val Ω (reconstruction dom.curl_bijective r))⟫_ℝ =
      (⟪curl Ω u-q.val, residual dom ν q r⟫_ℝ -
        ⟪curl Ω u-q.val,coupling dom q (curl Ω u-q.val)⟫_ℝ) +
      (⟪G-testGrad Ω q,turnField Ω F⟫_ℝ - ν * ‖G-testGrad Ω q‖^2) := by
  have hz := hu.sub (Seed.graph q)
  have hG : ⟪G-testGrad Ω q,G⟫_ℝ = ‖G-testGrad Ω q‖^2 - ⟪curl Ω u-q.val,lap q⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_right,lap_pairing q hz]
    ring
  rw [curlFlux,inner_sub_right,graph_curl hz,curl_reconstruction,inner_add_right,
    inner_sub_right,advection_error dom q u hu,real_inner_smul_right,hG,residual,map_sub,
    inner_sub_right,inner_sub_right,inner_sub_right,real_inner_smul_right]
  ring

/-- A pointwise power estimate at passage scale h. Its integrated
coefficient stays bounded when h times the coupling is bounded. -/
theorem power (hν : 0 < ν) (hh : 0 < h) (q : TestSpace Ω) (r : Scalar Ω)
    (u : X Ω) (G F : H Ω) (hu : DirichletGraph (curl Ω u) G) :
    2 * ⟪G-testGrad Ω q, curlFlux ν u G F -
        turnField Ω (val Ω (reconstruction dom.curl_bijective r))⟫_ℝ ≤
      ((2 * ‖h • coupling dom q‖ + 1) / h) * ‖curl Ω u-q.val‖^2 +
      (‖h • residual dom ν q r‖^2 / h + (1/ν) * ‖F‖^2) := by
  rw [power_identity dom ν q r u G F hu,mul_add,← add_assoc]
  exact add_le_add (transport_bound hh _ _ _) (viscosity_bound hν _ _)

end Planar.Interior.Passage
