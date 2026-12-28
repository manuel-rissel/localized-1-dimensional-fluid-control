module
public import Boundary.HarmonicPhase
public import Boundary.UnconditionalLifts
public import Planar.Linearised.WallBoundsSlice

/-! # Smooth extension of the imaginary part of a holomorphic primitive

We use the Cauchy–Riemann computation in Boundary.HarmonicPhase, then
extend the smooth function on the closure using the wall extension theorem.
-/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open Set Metric InnerProductSpace Filter Planar.Linearised.Wall.Sobolev
open scoped Topology ContDiff
variable {Ω Γ : Set Plane}

theorem extend_primitive (dom : Domain Ω Γ) {H : Plane → ℝ}
    (hi : ContDiffOn ℝ 1 H Ω) {D : Plane → Plane →L[ℝ] ℝ} (hc : ContDiff ℝ ∞ D)
    (hd : ∀ x ∈ Ω, HasFDerivAt H (D x) x) :
    ∃ G : Plane → ℝ, ContDiff ℝ ∞ G ∧ EqOn G H Ω := by
  obtain ⟨g,hg,he,hD⟩ := dom.extend_primitive hi (hc.of_le (by simp)) hd
  have hu := unique_wall dom
  have hs : ContDiffOn ℝ ∞ g (closure Ω) := by
    rw [contDiffOn_infty_iff_fderivWithin hu]
    exact ⟨(hg.differentiable (by simp)).differentiableOn,hc.contDiffOn.congr
      fun x hx => (hD x hx).hasFDerivWithinAt.fderivWithin (hu x hx)⟩
  obtain ⟨v,hv⟩ := smooth_slice dom hs
  exact ⟨v.val, smooth v, (hv.mono subset_closure).trans he⟩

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

theorem phase_extension (h : Domain Ω Γ) {u : Switched.Stream}
    {B : ℂ → ℂ} (hb : DifferentiableOn ℂ B (plane.symm '' Ω))
    (hr : ∀ x ∈ Ω, (B (plane.symm x)).re = u.ψ x) :
    ∃ A : ℂ → ℂ, ContDiff ℝ ∞ A ∧ DifferentiableOn ℂ A (plane.symm '' Ω) ∧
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
  have hc : ContDiff ℝ ∞ (fun x => Transit.dot (Extension.field u.ψ x)) := by
    have hk : ContDiff ℝ ∞ (Extension.field u.ψ) :=
      (Extension.field_smooth u.smooth).of_le (by simp)
    exact (hk.fst.smul contDiff_const).add (hk.snd.smul contDiff_const)
  obtain ⟨G,hG,he⟩ := extend_primitive h (fun x hx => (hi x hx).contDiffWithinAt) hc hd
  let A := plane.symm ∘ (fun x => (u.ψ x,G x)) ∘ plane
  refine ⟨A,plane.symm.contDiff.comp ((u.smooth.prodMk hG).comp
    plane.contDiff),hb.congr ?_,?_⟩
  · rintro z ⟨x,hx,rfl⟩
    apply plane.injective
    simp only [A,Function.comp_apply,plane.apply_symm_apply]
    exact Prod.ext (hr x hx).symm (he hx)
  · intro x _
    simp only [A,Function.comp_apply,plane.apply_symm_apply]
    exact congrArg Prod.fst (plane.apply_symm_apply (u.ψ x,G x))

end SingleControl.Chart
