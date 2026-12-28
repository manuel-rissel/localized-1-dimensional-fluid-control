module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropLocal
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Recovering the polynomial on the initial disk

The hypothesis is the local curl condition. The proof uses the four test
moments as a quotient. Surjectivity follows by the identity principle
and the fundamental lemma of the calculus of variations.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace
variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)}

theorem Four.analytic (p : Four) : AnalyticOnNhd ℝ p.eval univ := by
  intro x _
  unfold Four.eval Profile.sq
  exact ((analyticAt_const.add (analyticAt_const.mul analyticAt_fst)).add
    (analyticAt_const.mul analyticAt_snd)).add
      (analyticAt_const.mul ((analyticAt_fst.pow _).add (analyticAt_snd.pow _)))

theorem patch_ae {u v : Scalar Ω} (hD : IsOpen D) (hsub : D ⊆ Ω)
    (h : ∀ f ∈ patchTests Ω D, ⟪u,f⟫_ℝ = ⟪v,f⟫_ℝ) :
    ∀ᵐ x ∂volume.restrict Ω, x ∈ D → u x = v x := by
  have hz := zero_from_patch_tests hD hsub (u-v) (by
    intro f hf
    rw [inner_sub_left,h f hf,sub_self])
  filter_upwards [hz,Lp.coeFn_sub u v] with x hx he hxd
  specialize hx hxd
  rwa [he,Pi.sub_apply,sub_eq_zero] at hx

/-- Unique continuation for analytic representatives from local test pairings. -/
theorem analytic_patch_eq (dom : Domain Ω Γ) (hD : IsOpen D) (hsub : D ⊆ Ω)
    (hne : D.Nonempty) {u v : Scalar Ω} {g j : Plane → ℝ}
    (hg : AnalyticOnNhd ℝ g Ω) (hj : AnalyticOnNhd ℝ j Ω)
    (hu : ⇑u =ᵐ[volume.restrict Ω] g) (hv : ⇑v =ᵐ[volume.restrict Ω] j)
    (h : ∀ f ∈ patchTests Ω D, ⟪u,f⟫_ℝ = ⟪v,f⟫_ℝ) : u = v := by
  have hae : g =ᵐ[volume.restrict D] j := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (patch_ae hD hsub h),
      ae_restrict_of_ae_restrict_of_subset hsub hu, ae_restrict_of_ae_restrict_of_subset hsub hv,
      ae_restrict_mem hD.measurableSet] with x hx he hjx hxD
    exact he.symm.trans ((hx hxD).trans hjx)
  have he := Measure.eqOn_open_of_ae_eq hae hD
    (hg.continuousOn.mono hsub) (hj.continuousOn.mono hsub)
  obtain ⟨x,hx⟩ := hne
  let _ := dom.simplyConnected
  have hΩ : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hh := hg.eqOn_of_preconnected_of_eventuallyEq hj hΩ (hsub hx)
    (by filter_upwards [hD.mem_nhds hx] with y hy using he hy)
  apply Lp.ext
  filter_upwards [hu,hv,ae_restrict_mem dom.isOpen.measurableSet] with y hy hz hym
  exact hy.trans ((hh hym).trans hz.symm)

theorem fourDual_zero_of_local (dom : Domain Ω Γ) (hD : IsOpen D)
    (hsub : D ⊆ Ω) (hne : D.Nonempty) (p : Four)
    (h : ∀ f ∈ patchTests Ω D, ⟪p.scalar dom,f⟫_ℝ = 0) : fourDual p = 0 := by
  have he : p.eval =ᵐ[volume.restrict D] (fun _ : Plane => (0 : ℝ)) := by
    have hz := zero_from_patch_tests hD hsub (p.scalar dom) h
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hz,
      ae_restrict_of_ae_restrict_of_subset hsub (p.coe_scalar dom),
      ae_restrict_mem hD.measurableSet] with x hx he hxD
    exact he.symm.trans (hx hxD)
  have eq := Measure.eqOn_open_of_ae_eq he hD p.continuous.continuousOn continuousOn_const
  obtain ⟨x,hx⟩ := hne
  have hall : p.eval = fun _ => 0 := p.analytic.eq_of_eventuallyEq analyticOnNhd_const
    (by filter_upwards [hD.mem_nhds hx] with y hy using eq hy)
  have h₀ := congrFun hall (0,0)
  have hx₁ := congrFun hall (1,0)
  have hx₂ := congrFun hall (-1,0)
  have hy := congrFun hall (0,1)
  simp [Four.eval, Profile.sq] at h₀ hx₁ hx₂ hy
  have hp : p.first = 0 := by linarith
  have hq : p.second = 0 := by linarith
  have hr : p.radial = 0 := by linarith
  apply LinearMap.ext
  intro m
  simp [fourDual,h₀,hp,hq,hr]

theorem patch_moments_onto (dom : Domain Ω Γ) (hD : IsOpen D)
    (hsub : D ⊆ Ω) (hne : D.Nonempty) :
    ((fourMoments dom).domRestrict (patchTests Ω D)).range = ⊤ := by
  let M := (fourMoments dom).domRestrict (patchTests Ω D)
  apply eq_top_iff.mpr
  intro x _
  by_contra hx
  obtain ⟨A,hA,hxA⟩ := LinearMap.exists_extend_of_notMem (0 : M.range →ₗ[ℝ] ℝ) hx 1
  obtain ⟨p,rfl⟩ := exists_fourDual A
  have hz := fourDual_zero_of_local dom hD hsub hne p (by
    intro f hf
    rw [← fourDual_moments]
    exact LinearMap.congr_fun hA (M.rangeRestrict ⟨f,hf⟩))
  rw [hz,LinearMap.zero_apply] at hxA
  exact zero_ne_one hxA

/-- The four coefficients can be sampled by a fixed family of local tests. -/
theorem match_four_moments (dom : Domain Ω Γ) (hD : IsOpen D)
    (hsub : D ⊆ Ω) (hne : D.Nonempty) :
    ∃ S : MomentVector →ₗ[ℝ] patchTests Ω D,
      ∀ (f : Scalar Ω) (p : Four),
        ⟪p.scalar dom, (S (fourMoments dom f)).val⟫_ℝ = ⟪p.scalar dom, f⟫_ℝ := by
  obtain ⟨S,hS⟩ := LinearMap.exists_rightInverse_of_surjective _ (patch_moments_onto dom hD hsub hne)
  refine ⟨S,fun f p => ?_⟩
  rw [← fourDual_moments,← fourDual_moments]
  exact congrArg (fourDual p) (LinearMap.congr_fun hS (fourMoments dom f))

/-- Availability of the vorticities with the four prescribed moments on the disk. -/
def LocalCurls (E : Submodule ℝ (X Ω)) (D : Set Plane) : Prop :=
  ∀ f ∈ patchTests Ω D, (∀ p : Four, (∫ x in Ω, p.eval x * f x) = 0) →
    ∃ v ∈ E, curl Ω v = f

theorem local_polynomial (dom : Domain Ω Γ) (hD : IsOpen D)
    (hsub : D ⊆ Ω) (hne : D.Nonempty) (hl : LocalCurls E D)
    {ψ : Scalar Ω} (hψ : CurlOrthogonal E ψ) :
    ∃ p : Four, ∀ f ∈ patchTests Ω D, ⟪ψ,f⟫_ℝ = ⟪p.scalar dom,f⟫_ℝ := by
  obtain ⟨S,hS⟩ := match_four_moments dom hD hsub hne
  obtain ⟨p,hp⟩ := exists_fourDual
    ((innerₗ _ ψ).comp ((patchTests Ω D).subtype.comp S))
  refine ⟨p,?_⟩
  intro f hf
  let g := S (fourMoments dom f)
  obtain ⟨v,hv,he⟩ := hl (f-g.val) ((patchTests Ω D).sub_mem hf g.property) (by
    intro q
    have hh : ⟪q.scalar dom, f - g.val⟫_ℝ = 0 := by
      rw [inner_sub_right,hS f q,sub_self]
    rw [L2.inner_def] at hh
    refine Eq.trans (integral_congr_ae ?_) hh
    filter_upwards [q.coe_scalar dom] with x hx
    rw [Real.inner_apply,hx,mul_comm])
  have h := hψ v hv
  rw [he,inner_sub_right,sub_eq_zero] at h
  rw [← fourDual_moments,hp,h]
  rfl

end Planar.Interior
