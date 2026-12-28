module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropPatch

/-!
# Fixed local sampling and the analytic remainder of the adjoint source

A single bounded map replaces every test by a test on the original
disk with the same four moments. The adjoint extracts the polynomial.
If an analytic L² representative is known, agreement with its polynomial
on the disk suffices for equality on the full domain.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace
variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)}

/-- The range consists of local tests with the four prescribed moments. -/
structure Sampling (dom : Domain Ω Γ) (D : Set Plane) where
  cut : Scalar Ω →L[ℝ] Scalar Ω
  test : ∀ f, cut f ∈ patchTests Ω D
  moments : ∀ f, fourMoments dom (cut f) = fourMoments dom f
  polynomial : ∀ u, ∃ p : Four, cut.adjoint u = p.scalar dom

theorem sampling_exists (dom : Domain Ω Γ) (hD : IsOpen D) (hsub : D ⊆ Ω)
    (hne : D.Nonempty) : Nonempty (Sampling dom D) := by
  obtain ⟨S,hS⟩ := LinearMap.exists_rightInverse_of_surjective _ (patch_moments_onto dom hD hsub hne)
  have hc : Continuous (fourMoments dom) := by
    change Continuous (fun f : Scalar Ω =>
      (⟪Four.scalar ⟨1,0,0,0⟩ dom,f⟫_ℝ, ⟪Four.scalar ⟨0,1,0,0⟩ dom,f⟫_ℝ,
        ⟪Four.scalar ⟨0,0,1,0⟩ dom,f⟫_ℝ, ⟪Four.scalar ⟨0,0,0,1⟩ dom,f⟫_ℝ))
    fun_prop
  let R := (patchTests Ω D).subtype.comp S
  let cut : Scalar Ω →L[ℝ] Scalar Ω := ⟨R.comp (fourMoments dom),
    R.continuous_of_finiteDimensional.comp hc⟩
  refine ⟨⟨cut, fun f => (S (fourMoments dom f)).property,
    fun f => LinearMap.congr_fun hS (fourMoments dom f), ?_⟩⟩
  intro u
  obtain ⟨p,hp⟩ := exists_fourDual ((innerₗ _ u).comp R)
  refine ⟨p,?_⟩
  apply ext_inner_right ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left,← fourDual_moments,hp]
  rfl

namespace Sampling
variable {dom : Domain Ω Γ} (s : Sampling dom D)

theorem polynomial_pairing (p : Four) (f : Scalar Ω) :
    ⟪p.scalar dom,s.cut f⟫_ℝ = ⟪p.scalar dom,f⟫_ℝ := by
  rw [← fourDual_moments,← fourDual_moments,s.moments]

theorem local_agreement (hD : IsOpen D) (hsub : D ⊆ Ω) (hne : D.Nonempty)
    (hl : LocalCurls E D) {u : Scalar Ω} (hu : CurlOrthogonal E u) :
    ∀ f ∈ patchTests Ω D, ⟪u,f⟫_ℝ = ⟪s.cut.adjoint u,f⟫_ℝ := by
  obtain ⟨p,hp⟩ := local_polynomial dom hD hsub hne hl hu
  intro f hf
  rw [ContinuousLinearMap.adjoint_inner_left,hp f hf,hp _ (s.test f),s.polynomial_pairing]

theorem analytic_fixed (hD : IsOpen D) (hsub : D ⊆ Ω) (hne : D.Nonempty)
    {u : Scalar Ω} {g : Plane → ℝ} (hg : AnalyticOnNhd ℝ g Ω)
    (hu : ⇑u =ᵐ[volume.restrict Ω] g)
    (h : ∀ f ∈ patchTests Ω D, ⟪u,f⟫_ℝ = ⟪s.cut.adjoint u,f⟫_ℝ) :
    u = s.cut.adjoint u := by
  obtain ⟨p,hp⟩ := s.polynomial u
  rw [hp] at h ⊢
  exact analytic_patch_eq dom hD hsub hne hg (p.analytic.mono (subset_univ Ω))
    hu (p.coe_scalar dom) h

end Sampling

end Planar.Interior
