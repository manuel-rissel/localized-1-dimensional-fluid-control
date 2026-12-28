module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodGeometry
public import FlowAnalysis.ViscousProfiles

@[expose] public section

/-!
# Differential identities for changing the spatial period

All derivatives below are actual planar Fréchet derivatives. For the
time-preserving velocity scaling `u(x) = L • v(L⁻¹ • x)`, the first
derivative has no amplitude factor, the negative Laplacian has factor
`L⁻¹`, and the quadratic transport has factor `L`. Thus viscosity on the
unit torus is the physical viscosity divided by `L²`.
-/

noncomputable section

namespace FlowAnalysis.PeriodDifferential

open PeriodGeometry RealSmoothSobolev PhysicalStress ViscousProfiles Concentration

abbrev Plane := ℝ × ℝ

theorem fderiv_scale_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (hf : Differentiable ℝ f) (a c : ℝ) (p d : Plane) :
    fderiv ℝ (fun x => c • f (a • x)) p d = (c * a) • fderiv ℝ f (a • p) d := by
  have h := ((hf (a • p)).hasFDerivAt.comp p
    ((hasFDerivAt_id p).const_smul a)).const_smul c
  have he := congrArg (fun A : Plane →L[ℝ] E => A d) h.fderiv
  simpa only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, Pi.smul_def, Function.comp_def] using he

theorem fderiv_scalar_scale_apply {f : Plane → ℝ} (hf : Differentiable ℝ f)
    (a c : ℝ) (p d : Plane) :
    fderiv ℝ (fun x => c * f (a • x)) p d = (c * a) * fderiv ℝ f (a • p) d :=
  fderiv_scale_apply hf a c p d

theorem directionalWord_scale {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a c : ℝ) (vs : List Plane) (p : Plane) :
    directionalWord vs (fun x => c * f (a • x)) p =
      c * a ^ vs.length * directionalWord vs f (a • p) := by
  induction vs generalizing f c with
  | nil => simp [directionalWord]
  | cons d vs ih =>
    simp only [directionalWord]
    have he : (fun x => fderiv ℝ (fun y => c * f (a • y)) x d) =
        fun x => (c * a) * fderiv ℝ f (a • x) d := by
      funext x
      exact fderiv_scale_apply (hf.differentiable (by simp)) a c x d
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x d) :=
      (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp (hf.fderiv_right (by simp))
    rw [he, ih hd (c * a)]
    simp only [List.length_cons, pow_succ]
    ring

theorem fderiv_rescale {L : ℝ} (hL : 0 < L) (v : SmoothField) (p d : Plane) :
    fderiv ℝ (rescale hL v : Plane → Plane) p d =
      fderiv ℝ (v : Plane → Plane) (L⁻¹ • p) d := by
  change fderiv ℝ (fun x => L • (v : Plane → Plane) (L⁻¹ • x)) p d = _
  rw [fderiv_scale_apply ((RealSmoothSobolev.smooth v).differentiable (by simp)),
    mul_inv_cancel₀ hL.ne', one_smul]

theorem divergence_rescale {L : ℝ} (hL : 0 < L) (v : SmoothField) (p : Plane) :
    divergence (rescale hL v : Plane → Plane) p =
      divergence (v : Plane → Plane) (L⁻¹ • p) := by
  unfold divergence directional
  change fderiv ℝ (fun x => L * ((v : Plane → Plane) (L⁻¹ • x)).1) p (1, 0) +
    fderiv ℝ (fun x => L * ((v : Plane → Plane) (L⁻¹ • x)).2) p (0, 1) = _
  rw [fderiv_scalar_scale_apply ((RealSmoothSobolev.smooth v).fst.differentiable (by simp)),
    fderiv_scalar_scale_apply ((RealSmoothSobolev.smooth v).snd.differentiable (by simp)),
    mul_inv_cancel₀ hL.ne', one_mul, one_mul]

theorem scalarNegativeLaplacian_scale {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a c : ℝ) (p : Plane) :
    scalarNegativeLaplacian (fun x => c * f (a • x)) p =
      (c * a ^ 2) * scalarNegativeLaplacian f (a • p) := by
  unfold scalarNegativeLaplacian
  rw [directionalWord_scale hf, directionalWord_scale hf]
  simp only [List.length_cons, List.length_nil]
  ring

theorem negativeLaplacian_rescale {L : ℝ} (hL : 0 < L) (v : SmoothField) (p : Plane) :
    negativeLaplacian (rescale hL v : Plane → Plane) p =
      L⁻¹ • negativeLaplacian (v : Plane → Plane) (L⁻¹ • p) := by
  have hc : L * (L⁻¹) ^ 2 = L⁻¹ := by
    rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  apply Prod.ext
  · change scalarNegativeLaplacian (fun x => L * ((v : Plane → Plane) (L⁻¹ • x)).1) p = _
    rw [scalarNegativeLaplacian_scale (RealSmoothSobolev.smooth v).fst, hc]
    rfl
  · change scalarNegativeLaplacian (fun x => L * ((v : Plane → Plane) (L⁻¹ • x)).2) p = _
    rw [scalarNegativeLaplacian_scale (RealSmoothSobolev.smooth v).snd, hc]
    rfl

theorem transport_rescale {L : ℝ} (hL : 0 < L) (u v : SmoothField) (p : Plane) :
    transport (rescale hL u : Plane → Plane) (rescale hL v : Plane → Plane) p =
      L • transport (u : Plane → Plane) (v : Plane → Plane) (L⁻¹ • p) := by
  unfold transport
  rw [fderiv_rescale, rescale_apply, map_smul]

/-- The actual pressure scaling has the same factor as force and acceleration. -/
theorem pressure_derivative_scale {L : ℝ} (hL : 0 < L) {q : Plane → ℝ}
    (hq : Differentiable ℝ q) (p d : Plane) :
    fderiv ℝ (fun x => L ^ 2 * q (L⁻¹ • x)) p d =
      L * fderiv ℝ q (L⁻¹ • p) d := by
  rw [fderiv_scalar_scale_apply hq]
  have he : L ^ 2 * L⁻¹ = L := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
  rw [he]

/-- Time is unchanged: only the velocity amplitude changes its derivative. -/
theorem time_derivative_rescale {L : ℝ} (hL : 0 < L)
    (v : ℝ → SmoothField) (w : Plane → Plane) (t : ℝ)
    (hv : ∀ p, HasDerivAt (fun s => (v s : Plane → Plane) p) (w p) t) (p : Plane) :
    HasDerivAt (fun s => (rescale hL (v s) : Plane → Plane) p)
      (L • w (L⁻¹ • p)) t :=
  (hv (L⁻¹ • p)).const_smul L

end FlowAnalysis.PeriodDifferential
