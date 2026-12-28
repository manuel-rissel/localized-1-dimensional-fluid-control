module

public import SingleControl.Theorems.CountingBounded
public import SingleControl.TorusStressRank

/-! # Exhaustion of the bounded scalar quotient by the initial patch -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk WallEvolution Passage
open scoped Topology InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {W : Submodule ℝ V} {k : Energy.Forcing}

theorem closed_vorticities (dom : Domain Ω Γ) (hc : IsClosed (E : Set (X Ω))) :
    IsClosed (vorticities E : Set (Scalar Ω)) := by
  have he : (vorticities E : Set (Scalar Ω)) = reconstruction dom.curl_bijective ⁻¹' (E : Set (X Ω)) :=
    Set.ext fun f => mem_vorticities dom f
  rw [he]
  exact hc.preimage (reconstruction dom.curl_bijective).continuous

/-- The existing adjoint transport identity gives patch agreement.
It suffices here to conclude equality in the quotient, without invoking
the polynomial classification. -/
theorem quotient_exhaustion (dom : Domain Ω Γ) (hc : IsClosed (E : Set (X Ω)))
    (s : Sampling dom D)
    (ha : ∀ x ∈ Ω, ∃ B : Set Plane, x ∈ B ∧ IsOpen B ∧ B ⊆ Ω ∧ PatchAgreement s E B)
    (f : Scalar Ω) :
    (vorticities E).mkQ f = (vorticities E).mkQ (s.cut f) := by
  let M := vorticities E
  have : Nonempty Ω := dom.nonempty.to_subtype
  choose B hx ho hs hB using fun x : Ω => ha _ x.property
  have hcov : Ω ⊆ ⋃ i, B i := fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩
  obtain ⟨i,hi⟩ := (HereditarilyLindelofSpace.isLindelof Ω).indexed_countable_subcover B ho hcov
  apply (Submodule.Quotient.eq M).mpr
  apply Submodule.topologicalClosure_minimal M le_rfl (closed_vorticities dom hc)
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro ψ hψ
  have hu : CurlOrthogonal E ψ := fun v hv =>
    (Submodule.mem_orthogonal' M ψ).mp hψ _ ⟨v,hv,rfl⟩
  have hp (n : ℕ) : ∀ᵐ x ∂volume.restrict Ω, x ∈ B (i n) → ψ x = s.cut.adjoint ψ x :=
    patch_ae (ho _) (hs _) (hB (i n) ψ hu)
  have he : ψ = s.cut.adjoint ψ := by
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr hp,ae_restrict_mem dom.isOpen.measurableSet] with y hy hym
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hi hym)
    exact hy n hn
  rw [inner_sub_right,← ContinuousLinearMap.adjoint_inner_left,← he,sub_self]

/-- The global bound follows from the finite-dimensional image of the
initial patch and the transport of its test classes. -/
theorem rank_of_flows (dom : Domain Ω Γ) (hc : IsClosed (E : Set (X Ω)))
    (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω)
    (hl : LocalCurls E D) (hf : FlowData E D) :
    Module.Finite ℝ (Scalar Ω ⧸ vorticities E) ∧
      Module.finrank ℝ (Scalar Ω ⧸ vorticities E) ≤ 4 := by
  obtain ⟨s⟩ := sampling_exists dom ho hi hn
  have ha := agreement_near_points dom D ho hi hn hl hf s
  obtain ⟨⟨L,hL⟩,_⟩ := LocalMoments.rank dom ho hn hi (vorticities E) hl
  have hut : Function.Surjective L := by
    intro z
    obtain ⟨f,rfl⟩ := (vorticities E).mkQ_surjective z
    exact ⟨fourMoments dom (s.cut f),((quotient_exhaustion dom hc s ha f).trans
      (hL _ (s.test f))).symm⟩
  exact ⟨Module.Finite.of_surjective L hut,by simpa [MomentVector,Module.finrank_prod]
    using LinearMap.finrank_le_finrank_of_surjective hut⟩

/-- Global codimension at most four for either bounded-domain return rule,
assuming only the initial local saturation. -/
theorem bounded_rank (dom : Domain Ω Γ) (hc : IsClosed (W : Set V))
    (hs : Energy.Stable dom j k W) (hl : Energy.Local j W) :
    let E := W.comap j.toLinearMap
    Module.Finite ℝ (Scalar Ω ⧸ vorticities E) ∧
      Module.finrank ℝ (Scalar Ω ⧸ vorticities E) ≤ 4 := by
  obtain ⟨z,r,hr,hi,h⟩ := hl
  have ho := disk_open z r
  have hn := disk_nonempty z hr
  have hsub := subset_closure.trans hi
  have he : IsClosed ((W.comap j.toLinearMap : Submodule ℝ (X Ω)) : Set (X Ω)) :=
    hc.preimage j.continuous
  have hlocal := (lemma_6_1 dom hr hsub he).mp h
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  exact rank_of_flows dom he ho hn hsub hlocal (Tests.flowData
    ((tests_le_iff dom).mpr hlocal) (Tests.traceRich dom ho hn hsub hG)
    hG.flux (Tests.allValues dom ho hsub hn) (constant_paths dom _).paths (AngularExample.constant_stable hs.pull))

end SingleControl.Counting
