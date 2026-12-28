module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropMotion
public import Planar.InteriorProof.PropPhysical

/-!
# The polynomial characterization of curl annihilators from localized curls and linearised flow data

All moves use the same initial patch to determine the four coefficients.
Local test identities are transported as identities for every annihilator,
including those obtained by applying an inverse adjoint. Only after the
open cover is chosen is a countable family of null sets discarded.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)}

theorem agreement_near_points (dom : Domain Ω Γ) (D : Set Plane)
    (hD : IsOpen D) (hsub : D ⊆ Ω) (hne : D.Nonempty)
    (hl : LocalCurls E D) (flows : FlowData E D) (s : Sampling dom D) :
    ∀ x ∈ Ω, ∃ B : Set Plane, x ∈ B ∧ IsOpen B ∧ B ⊆ Ω ∧ PatchAgreement s E B := by
  let U := {x | ∃ B : Set Plane, x ∈ B ∧ IsOpen B ∧ B ⊆ Ω ∧ PatchAgreement s E B}
  have hs : U ⊆ Ω := by
    rintro x ⟨B,hx,_,hB,_⟩
    exact hB hx
  have hD' : PatchAgreement s E D :=
    fun _ hψ => s.local_agreement hD hsub hne hl hψ
  obtain ⟨x,hx⟩ := hne
  have hU : U.Nonempty := ⟨x,D,hx,hD,hsub,hD'⟩
  have ho : Ω ⊆ U := by
    apply flows.full_of_invariant dom hs hU
    rintro m hm t y ⟨B,hy,hopen,hB,hagr⟩
    refine ⟨m.φ t '' B,mem_image_of_mem _ hy, m.image_open dom.isOpen t hopen hB,
      m.image_subset t hB,?_⟩
    exact hagr.transport hm.1 hm.2 hD hsub ⟨x,hx⟩ hl (m.tests t B hopen hB)
  exact fun _ hx => ho hx

theorem propagates_of_local_agreement (dom : Domain Ω Γ) (s : Sampling dom D)
    (h : ∀ x ∈ Ω, ∃ B : Set Plane, x ∈ B ∧ IsOpen B ∧ B ⊆ Ω ∧ PatchAgreement s E B) :
    Propagates E := by
  let _ : Nonempty Ω := dom.nonempty.to_subtype
  choose B hx ho hs ha using (fun x : Ω => h x.val x.property)
  have hcov : Ω ⊆ ⋃ i, B i :=
    fun x hxm => mem_iUnion.mpr ⟨⟨x,hxm⟩,hx ⟨x,hxm⟩⟩
  obtain ⟨j,hj⟩ := (HereditarilyLindelofSpace.isLindelof Ω).indexed_countable_subcover B ho hcov
  intro ψ hψ
  have hpatch (n : ℕ) : ∀ᵐ x ∂volume.restrict Ω,
      x ∈ B (j n) → ψ x = s.cut.adjoint ψ x :=
    patch_ae (ho _) (hs _) (ha (j n) ψ hψ)
  have he : ψ = s.cut.adjoint ψ := by
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr hpatch, ae_restrict_mem dom.isOpen.measurableSet]
      with y hy hym
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hj hym)
    exact hy n hn
  obtain ⟨p,hp⟩ := s.polynomial ψ
  refine ⟨p,?_⟩
  rw [he.trans hp]
  exact p.coe_scalar dom

/-- The input is the local curl condition. The remaining flow inputs are
pointwise spanning, curl invariance, the analytic representation of the nonlocal functional, and
the regularity and evolution properties of the point and vorticity flows. -/
theorem propagates_of_flows (dom : Domain Ω Γ) (D : Set Plane)
    (hD : IsOpen D) (hsub : D ⊆ Ω) (hne : D.Nonempty)
    (hl : LocalCurls E D) (flows : FlowData E D) : Propagates E := by
  obtain ⟨s⟩ := sampling_exists dom hD hsub hne
  exact propagates_of_local_agreement dom s
    (agreement_near_points dom D hD hsub hne hl flows s)

end Planar.Interior
