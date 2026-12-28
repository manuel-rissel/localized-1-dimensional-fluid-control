module
public import SingleControl.SmoothPhase

/-! # Smooth Riemann coordinate with nondegenerate boundary derivative

This is the factorization in Boundary.DiscDirichlet with the smooth
phase extension in place of its first-order extension.
-/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open Set Metric Filter
open scoped Topology ContDiff
variable {Ω Γ : Set Plane}

theorem conjugate (h : Domain Ω Γ) {u : Switched.Stream} (hu : u.Harmonic Ω) :
    ∃ A : ℂ → ℂ, ContDiff ℝ ∞ A ∧ DifferentiableOn ℂ A (plane.symm '' Ω) ∧
      ∀ x ∈ closure Ω, (A (plane.symm x)).re = u.ψ x := by
  obtain ⟨d⟩ := h.discMap
  have ho : IsOpen (plane.symm '' Ω) := plane.symm.toHomeomorph.isOpen_image.mpr h.isOpen
  have hi := d.bij.invOn_invFunOn
  have hb := d.bij.symm hi.symm
  have hf := holomorphic_inverse isOpen_ball ho d.holo d.bij hb hi
  obtain ⟨B,_,hB,he⟩ := h.harmonic_phase d hf hi.symm hb hu
  exact phase_extension h hB fun x hx => he x (subset_closure hx)

theorem smooth_inverse (d : DiscMap Ω) (h : Domain Ω Γ)
    (hr : SmoothDirichlet Ω) :
    ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ DifferentiableOn ℂ F (plane.symm '' Ω) ∧
      InvOn d.g F (plane.symm '' Ω) (ball 0 1) ∧
      MapsTo F (plane.symm '' Ω) (ball 0 1) ∧
      ∀ x ∈ frontier Ω, ‖F (plane.symm x)‖ = 1 := by
  let U := plane.symm '' Ω
  obtain ⟨u,hu,hw⟩ := h.logarithmic_data d hr
  obtain ⟨A,hA,hhol,he⟩ := conjugate h hu
  let v := fun x : ℂ => ‖x - d.g 0‖ * Real.exp (-(A x).re)
  have hv : Continuous v :=
    (continuous_id.sub continuous_const).norm.mul
      (Real.continuous_exp.comp (Complex.continuous_re.comp hA.continuous).neg)
  have ht (x : Plane) (hx : x ∈ frontier Ω) : v (plane.symm x) = 1 := by
    unfold v
    rw [he x hx.1]
    exact hw x hx
  obtain ⟨c,hc,hrot⟩ := factor_disc d.holo d.bij.injOn (hhol.comp d.holo d.bij.mapsTo)
    (h.disc_boundary_limit d hv ht)
  let F := fun x : ℂ => ((x - d.g 0) * Complex.exp (-A x)) / c
  have hF : ContDiff ℝ ∞ F :=
    ((contDiff_id.sub contDiff_const).mul hA.neg.cexp).div_const c
  have hah : DifferentiableOn ℂ F U :=
    ((differentiableOn_id.sub_const _).mul hhol.neg.cexp).div_const _
  have hc' : c ≠ 0 := norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero)
  have hleft : LeftInvOn F d.g (ball 0 1) := by
    intro z hz
    unfold F
    rw [show (d.g z - d.g 0) * Complex.exp (-A (d.g z)) = c * z from hrot z hz,
      mul_comm, mul_div_cancel_right₀ _ hc']
  refine ⟨F,hF,hah,⟨?_,hleft⟩,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := d.bij.surjOn hx
    rw [hleft hz]
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := d.bij.surjOn hx
    rwa [hleft hz]
  · intro x hx
    unfold F
    rw [norm_div,norm_mul,Complex.norm_exp,Complex.neg_re,hc,div_one]
    exact ht x hx

end SingleControl.Chart
