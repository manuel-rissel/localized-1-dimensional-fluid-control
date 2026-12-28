module
public import Boundary.DiscFactor
public import Boundary.HarmonicPhase
public import Boundary.LogBoundary
public import Boundary.InteriorBall
public import Boundary.DiscInverseExtension

/-!
# Boundary regularity of the disc map from one Dirichlet solution

Let a = g(0). Solve the Dirichlet problem with boundary value log |z − a|
and choose a holomorphic function A with this real part. The map
(z − a) exp(−A(z)) sends the boundary to the unit circle. Its composition
with g is a rotation by the maximum principle. This gives an ambient C¹
extension of the inverse map without assuming any boundary values of g.
An interior tangent disc rules out a critical point on the wall.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Filter Metric Spatial HalfPlane
open scoped Topology

variable {Ω Γ : Set Plane}

theorem DiscMap.dirichlet_inverse (d : DiscMap Ω) (h : Domain Ω Γ)
    (hr : SmoothDirichlet Ω) :
    ∃ F : ℂ → ℂ, ContDiff ℝ 1 F ∧ DifferentiableOn ℂ F (plane.symm '' Ω) ∧
      InvOn d.g F (plane.symm '' Ω) (ball 0 1) ∧
      MapsTo F (plane.symm '' Ω) (ball 0 1) ∧
      ∀ x ∈ frontier Ω, ‖F (plane.symm x)‖ = 1 := by
  let U := plane.symm '' Ω
  have ho : IsOpen U := plane.symm.toHomeomorph.isOpen_image.mpr h.isOpen
  have hi := d.bij.invOn_invFunOn
  have hb := d.bij.symm hi.symm
  have hf := holomorphic_inverse isOpen_ball ho d.holo d.bij hb hi
  obtain ⟨u,hu,hw⟩ := h.logarithmic_data d hr
  obtain ⟨A,hA,hhol,he⟩ := h.harmonic_phase d hf hi.symm hb hu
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
  have hF : ContDiff ℝ 1 F :=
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

theorem DiscMap.c1_of_dirichlet (d : DiscMap Ω) (h : Domain Ω Γ)
    (hr : SmoothDirichlet Ω) : d.C1Extension := by
  obtain ⟨F,hF,hhol,hi,hm,hb⟩ := d.dirichlet_inverse h hr
  exact d.of_inverse_extension h hF hi hb fun x hx =>
    h.interior_schwarz hF hhol hm x hx (hb x hx)

end LocalizedBoundary
