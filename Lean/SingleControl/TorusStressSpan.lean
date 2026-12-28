module
public import SingleControl.TorusStressRank

/-! # The closed span of all local interaction curls -/

@[expose] public noncomputable section
namespace SingleControl.LocalMoments
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Shifts WallEvolution
open TwoDisk (Supported)
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ D : Set Plane} {z : Plane} {r : ℝ}

/-- Both smooth inputs are supported inside the disk. The result is
the actual mixed curl viewed as a scalar L² class. -/
def interactions (D : Set Plane) : Set (Scalar D) :=
  {f | ∃ u v, Supported D u ∧ Supported D v ∧
    ⇑f =ᵐ[volume.restrict D] TwoDisk.mixed u v}

def generated (D : Set Plane) := (Submodule.span ℝ (interactions D)).topologicalClosure

def potential (M : Submodule ℝ (Scalar D)) := M.comap (curl D).toLinearMap

theorem own_convections (dom : Domain D Γ) : LocalConvections (potential (generated D)) D := by
  intro u hd hc hi hu
  have hs : Supported D u := ⟨hd,hc,hi,hu⟩
  obtain ⟨v,hv⟩ := TorusStress.conv_preimage dom hs
  refine ⟨v,?_,hv⟩
  have hm : curl D v + curl D v ∈ interactions D := by
    refine ⟨u,u,hs,hs,?_⟩
    exact (Lp.coeFn_add _ _).trans (hv.add hv)
  have hg : curl D v + curl D v ∈ generated D :=
    (Submodule.span ℝ _).le_topologicalClosure (Submodule.subset_span hm)
  change curl D v ∈ generated D
  rw [← two_smul ℝ] at hg
  simpa only [inv_smul_smul₀ (two_ne_zero (α := ℝ))] using (generated D).smul_mem (2:ℝ)⁻¹ hg

def polynomials (dom : Domain D Γ) : Submodule ℝ (Scalar D) :=
  Submodule.span ℝ (Set.range fun p : Four => p.scalar dom)

theorem polynomial_test (dom : Domain D Γ) (f : Scalar D) :
    f ∈ (polynomials dom)ᗮ ↔ ∀ p : Four, (∫ x in D, p.eval x * f x) = 0 := by
  simp_rw [pairing dom]
  rw [Submodule.mem_orthogonal]
  constructor
  · exact fun h p => h _ (Submodule.subset_span ⟨p,rfl⟩)
  intro h v hv
  have hsub : polynomials dom ≤ LinearMap.ker (innerₗ _ f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (real_inner_comm _ _).trans (h p)
  exact (real_inner_comm _ _).trans (LinearMap.mem_ker.mp (hsub hv))

theorem contained (hr : 0 < r) (z : Plane) :
    generated (disk z r) ≤ (polynomials (TorusStress.auxiliary_domain z hr))ᗮ := by
  have dom := TorusStress.auxiliary_domain z hr
  let P := polynomials dom
  have hc : IsClosed (potential Pᗮ : Set (X (disk z r))) :=
    P.isClosed_orthogonal.preimage (curl _).continuous
  have ht : LocalCurls (potential Pᗮ) (disk z r) := by
    intro f _ hf
    obtain ⟨v,hv⟩ := dom.curl_bijective.2 f
    refine ⟨v,?_,hv⟩
    change curl _ v ∈ Pᗮ
    rw [hv]
    exact (polynomial_test dom f).mpr hf
  have hp := (TwoDisk.lemma_6_1 dom hr Subset.rfl hc).mpr ht
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) P.isClosed_orthogonal
  rintro f ⟨u,v,hu,hv,he⟩
  obtain ⟨w,hw,hw'⟩ := TwoDisk.local_mixed hr hp hu.smooth hu.compact hu.inside hu.sol
    hv.smooth hv.compact hv.inside hv.sol
  have hh : f = curl _ w := Lp.ext (he.trans hw'.symm)
  rw [hh]
  exact hw

theorem orthogonal (hr : 0 < r) (z : Plane) :
    (generated (disk z r))ᗮ ≤ polynomials (TorusStress.auxiliary_domain z hr) := by
  have dom := TorusStress.auxiliary_domain z hr
  have hc : IsClosed (potential (generated (disk z r)) : Set (X (disk z r))) :=
    (Submodule.isClosed_topologicalClosure _).preimage (curl _).continuous
  have hl := (TwoDisk.lemma_6_1 dom hr Subset.rfl hc).mp (own_convections dom)
  have h := (InteriorBridge.polynomial_iff dom dom.isOpen dom.nonempty Subset.rfl hc).mp hl
  intro ψ hψ
  obtain ⟨p,hp⟩ := h ψ (fun v hv => (Submodule.mem_orthogonal' _ _).mp hψ _ hv)
  have he : p.scalar dom = ψ := by
    apply Lp.ext
    filter_upwards [hp,p.coe_scalar dom,ae_restrict_mem dom.isOpen.measurableSet]
      with x hx he hi using he.trans (hx hi).symm
  exact Submodule.subset_span ⟨p,he⟩

theorem closed_span (hr : 0 < r) (z : Plane) :
    generated (disk z r) = (polynomials (TorusStress.auxiliary_domain z hr))ᗮ := by
  apply le_antisymm (contained hr z)
  have hi := Submodule.orthogonal_le (orthogonal hr z)
  have hc : IsClosed (generated (disk z r) : Set (Scalar (disk z r))) :=
    Submodule.isClosed_topologicalClosure _
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hi
  exact hi.trans (Submodule.topologicalClosure_minimal _ le_rfl hc)

end SingleControl.LocalMoments
