module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.WallSpace

/-!
# A regular closed angular parametrization

The regular extension of the conformal disc map supplies the global
curve. Differentiating a defining function along it relates the angular
derivative of a polynomial to the flux of its rotated gradient.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane}

/-- The curve is the boundary value of a single conformal chart on
the unit disc. The interior chart and its boundary extension agree. -/
def AngularParametrized (Ω : Set Plane) (γ : ℝ → Plane) : Prop :=
  ∃ F : ℂ → ℂ, ContDiff ℝ 1 F ∧ DifferentiableOn ℂ F (Metric.ball 0 1) ∧
    BijOn F (Metric.ball 0 1) (HalfPlane.plane.symm '' Ω) ∧
    γ = fun t : ℝ => HalfPlane.plane (F (Complex.exp (t * Complex.I)))

theorem angular_curve (dom : Domain Ω Γ) :
    ∃ γ : ℝ → Plane, ContDiff ℝ 1 γ ∧ (∀ t, deriv γ t ≠ 0) ∧
      γ Real.pi = γ (-Real.pi) ∧ (∀ t, γ t ∈ frontier Ω) ∧
      (∀ x ∈ frontier Ω, ∃ t : WallParameter, γ t.val = x) ∧ AngularParametrized Ω γ := by
  obtain ⟨d⟩ := dom.discMap
  obtain ⟨F,hF,ha,hb,hn⟩ :=
    DiscMap.regularBoundary dom (DiscMap.regularExtension dom (dom.disc_extension d))
  let e (t : ℝ) := Complex.exp (t * Complex.I)
  have he : ContDiff ℝ 1 e := (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have he' (t : ℝ) : HasDerivAt e (e t * Complex.I) t := by
    simpa [e] using (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp)
  let H := HalfPlane.plane ∘ F
  have hH : ContDiff ℝ 1 H := HalfPlane.plane.contDiff.comp hF
  have hHi (t : ℝ) : Function.Injective (fderiv ℝ H (e t)) := by
    unfold H
    rw [fderiv_comp _ HalfPlane.plane.differentiable.differentiableAt
      (hF.differentiable (by simp) _), HalfPlane.plane.fderiv]
    exact HalfPlane.plane.injective.comp (hn _ (Complex.norm_exp_ofReal_mul_I t))
  refine ⟨H ∘ e,hH.comp he,?_,?_,?_,?_,F,hF,d.holo.congr ha,d.bij.congr ha.symm,rfl⟩
  · intro t
    have h := (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (he' t)
    rw [h.deriv]
    exact (map_ne_zero_iff _ (hHi t)).mpr (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)
  · have h : e Real.pi = e (-Real.pi) := by
      simp [e,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    exact congrArg H h
  · intro t
    exact hb.mapsTo (mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I t))
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := hb.surjOn hx
    have h : e z.arg = z := by
      simpa only [mem_sphere_zero_iff_norm.mp hz,Complex.ofReal_one,one_mul] using
        Complex.norm_mul_exp_arg_mul_I z
    exact ⟨⟨z.arg,(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩,congrArg H h⟩

private theorem tangent_factor (v : Plane) (hv : v ≠ 0) (r s : ℝ)
    (h : v.1*r + v.2*s = 0) :
    ∃ a : ℝ, a*v.1 = -s ∧ a*v.2 = r := by
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := fun h => hv (Prod.ext hx h)
    rw [hx,zero_mul,zero_add] at h
    have hs := (mul_eq_zero.mp h).resolve_left hy
    exact ⟨r/v.2, by rw [hx,hs,mul_zero,neg_zero],div_mul_cancel₀ _ hy⟩
  refine ⟨-s/v.1,div_mul_cancel₀ _ hx,?_⟩
  rw [div_mul_eq_mul_div,div_eq_iff hx]
  linarith

/-- All normal evaluations at one boundary point use the same scalar
factor. This does not require an arclength parametrization. -/
theorem wall_normal_scaling (dom : Domain Ω Γ) {γ : ℝ → Plane} (hγ : ContDiff ℝ 1 γ)
    (hw : ∀ t, γ t ∈ frontier Ω) (t : ℝ) (ht : deriv γ t ≠ 0) :
    ∃ (ρ : Plane → ℝ) (a : ℝ),
      ContDiff ℝ ∞ ρ ∧ gradient ρ (γ t) ≠ 0 ∧
      (∀ᶠ y in 𝓝 (γ t), y ∈ Ω ↔ ρ y < 0) ∧
      ∀ p : Four, fderiv ℝ ρ (γ t) (Extension.field p.eval (γ t)) =
        a * -deriv (p.eval ∘ γ) t := by
  obtain ⟨ρ,hρ,_,hn,hz⟩ := dom.smooth _ (hw t)
  have he : ρ ∘ γ =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [(hγ.continuous.continuousAt (x := t)).eventually hz.eventually_nhds] with r hr
    exact Chart.defining_zero hρ.continuous (hw r) hr
  have hd := (hγ.differentiable (by simp) t).hasDerivAt
  have h₀ := ((hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd).unique
    ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he)
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates] at h₀
  simp only [smul_eq_mul] at h₀
  obtain ⟨a,h₁,h₂⟩ := tangent_factor _ ht _ _ h₀
  refine ⟨ρ,a,hρ,hn,hz,?_⟩
  intro p
  have hp : Differentiable ℝ p.eval := by unfold Four.eval Profile.sq; fun_prop
  rw [((hp _).hasFDerivAt.comp_hasDerivAt t hd).deriv,
      FlowAnalysis.PhysicalStress.clm_apply_coordinates,
      FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ p.eval _) (deriv γ t)]
  simp only [Extension.field, smul_eq_mul]
  linear_combination fderiv ℝ p.eval (γ t) (1,0) * h₁ +
    fderiv ℝ p.eval (γ t) (0,1) * h₂

end Planar.Interior
