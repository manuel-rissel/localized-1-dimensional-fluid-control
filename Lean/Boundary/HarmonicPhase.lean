module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Representation
public import Boundary.PotentialExtension

/-!
# A holomorphic phase up to the wall

Pull back the smooth harmonic function to the disc to obtain a single
holomorphic function with the prescribed real part. On returning to the
fluid, the Cauchy–Riemann equations express the derivative of its imaginary
part in terms of the given smooth function. The primitive extension theorem
therefore applies before any boundary regularity of the disc map is known.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set HalfPlane Metric Spatial InnerProductSpace Filter
open scoped Topology
variable {Ω Γ : Set Plane}

private theorem phase_turn {B : ℂ → ℂ} {x : Plane}
    (hd : DifferentiableAt ℂ B (plane.symm x)) :
    fderiv ℝ (realChart B) x (0,1) = Transit.turn (fderiv ℝ (realChart B) x (1,0)) := by
  have hd' := plane.hasFDerivAt.comp x
    ((hd.hasFDerivAt.restrictScalars ℝ).comp x plane.symm.hasFDerivAt)
  change fderiv ℝ (plane ∘ B ∘ plane.symm) x (0,1) =
    Transit.turn (fderiv ℝ (plane ∘ B ∘ plane.symm) x (1,0))
  rw [hd'.fderiv]
  let D := fderiv ℂ B (plane.symm x)
  change plane (D (plane.symm (0,1))) = Transit.turn (plane (D (plane.symm (1,0))))
  have h₁ : plane.symm (1,0) = 1 := by apply plane.injective; simp [plane]
  have h₂ : plane.symm (0,1) = Complex.I := by apply plane.injective; simp [plane]
  rw [h₁,h₂,show D Complex.I = Complex.I • D 1 by rw [← map_smul,smul_eq_mul,mul_one]]
  ext <;> simp [plane,Transit.turn]

private theorem phase_extension (h : Domain Ω Γ) {u : Switched.Stream}
    {B : ℂ → ℂ} (hb : DifferentiableOn ℂ B (plane.symm '' Ω))
    (hr : ∀ x ∈ Ω, (B (plane.symm x)).re = u.ψ x) :
    ∃ A : ℂ → ℂ, ContDiff ℝ 1 A ∧ DifferentiableOn ℂ A (plane.symm '' Ω) ∧
      ∀ x ∈ closure Ω, (A (plane.symm x)).re = u.ψ x := by
  let H := fun x : Plane => (B (plane.symm x)).im
  have ho : IsOpen (plane.symm '' Ω) := plane.symm.toHomeomorph.isOpen_image.mpr h.isOpen
  have hi (x : Plane) (hx : x ∈ Ω) : ContDiffAt ℝ 1 H x := by
    have ha := hb.analyticOnNhd ho _ (mem_image_of_mem plane.symm hx)
    exact (plane.contDiff.contDiffAt.comp x
      ((ha.contDiffAt.restrict_scalars ℝ).comp x plane.symm.contDiff.contDiffAt)).snd
  have hd (x : Plane) (hx : x ∈ Ω) :
      HasFDerivAt H (Transit.dot (Extension.field u.ψ x)) x := by
    have hx' := mem_image_of_mem plane.symm hx
    have ht := phase_turn ((hb _ hx').differentiableAt (ho.mem_nhds hx'))
    have hs := (hi x hx).differentiableAt (by simp)
    have he : realChart B =ᶠ[𝓝 x] (fun y => (u.ψ y,H y)) :=
      (h.isOpen.eventually_mem hx).mono fun y hy => Prod.ext (hr y hy) rfl
    have hp := ((u.smooth.differentiable (by simp) x).hasFDerivAt.prodMk hs.hasFDerivAt).fderiv
    rw [he.fderiv_eq,hp] at ht
    have h₁ : fderiv ℝ H x (1,0) = -fderiv ℝ u.ψ x (0,1) := by
      simpa [Transit.turn] using (congrArg Neg.neg (congrArg Prod.fst ht)).symm
    have h₂ : fderiv ℝ H x (0,1) = fderiv ℝ u.ψ x (1,0) :=
      congrArg Prod.snd ht
    apply hs.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates _ v,h₁,h₂]
    simp [Transit.dot,Extension.field,mul_comm]
  have hc : ContDiff ℝ 1 (fun x => Transit.dot (Extension.field u.ψ x)) := by
    have hk : ContDiff ℝ 1 (Extension.field u.ψ) :=
      (Extension.field_smooth u.smooth).of_le (by simp)
    exact (hk.fst.smul contDiff_const).add (hk.snd.smul contDiff_const)
  obtain ⟨G,hG,he,_⟩ := h.extend_primitive (fun x hx => (hi x hx).contDiffWithinAt) hc hd
  let A := plane.symm ∘ (fun x => (u.ψ x,G x)) ∘ plane
  refine ⟨A,plane.symm.contDiff.comp (((u.smooth.of_le (by simp)).prodMk hG).comp
    plane.contDiff),hb.congr ?_,?_⟩
  · rintro z ⟨x,hx,rfl⟩
    apply plane.injective
    simp only [A,Function.comp_apply,plane.apply_symm_apply]
    exact Prod.ext (hr x hx).symm (he hx)
  · intro x _
    simp only [A,Function.comp_apply,plane.apply_symm_apply]
    exact congrArg Prod.fst (plane.apply_symm_apply (u.ψ x,G x))

theorem Domain.harmonic_phase (h : Domain Ω Γ) (d : DiscMap Ω) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (plane.symm '' Ω))
    (hi : InvOn d.g f (plane.symm '' Ω) (ball 0 1))
    (hb : BijOn f (plane.symm '' Ω) (ball 0 1))
    {u : Switched.Stream} (hu : u.Harmonic Ω) :
    ∃ A : ℂ → ℂ, ContDiff ℝ 1 A ∧ DifferentiableOn ℂ A (plane.symm '' Ω) ∧
      ∀ x ∈ closure Ω, (A (plane.symm x)).re = u.ψ x := by
  have hh : HarmonicOnNhd ((u.ψ ∘ plane) ∘ d.g) (ball 0 1) := by
    intro z hz
    have hm : d.g z ∈ plane ⁻¹' Ω := by
      obtain ⟨x,hx,he⟩ := d.bij.mapsTo hz
      rwa [mem_preimage,← he,plane.apply_symm_apply]
    exact harmonic_comp (hu.on_plane h.isOpen _ hm) (d.holo.analyticOnNhd isOpen_ball _ hz)
  obtain ⟨F,hF,he⟩ := hh.exists_analyticOnNhd_ball_re_eq
  apply phase_extension h (hF.differentiableOn.comp hf hb.mapsTo)
  intro x hx
  have hx' := mem_image_of_mem plane.symm hx
  simpa only [Function.comp_apply,hi.1 hx',plane.apply_symm_apply] using he (hb.mapsTo hx')

end LocalizedBoundary
