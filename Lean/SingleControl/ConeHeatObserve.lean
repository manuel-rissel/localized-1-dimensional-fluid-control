module
public import SingleControl.ConeHeatBootstrap

/-! # Continuous observation of the Dirichlet inverse on the closed domain -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

variable {M : Scalar Ω →L[ℝ] H Ω} {α : ℝ → ℝ} {Z : ℝ → Scalar Ω}

open SingleControl.Pulse.Cartesian (potentialMap potential_weak)
variable {Y : Plane → Plane}

/-- Extend a continuous function on the closure by zero outside. -/
def ext (f : C(closure Ω,ℝ)) (x : Plane) : ℝ := by
  classical
  exact if hx : x ∈ closure Ω then f ⟨x,hx⟩ else 0

theorem ext_mem (f : C(closure Ω,ℝ)) {x : Plane} (hx : x ∈ closure Ω) :
    ext f x = f ⟨x,hx⟩ := by simp only [ext,dite_eq_left hx]

theorem ext_cont (f : C(closure Ω,ℝ)) : ContinuousOn (ext f) (closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr (fun x => (ext_mem f x.property).symm)

theorem eq_of_ae {f g : Plane → ℝ} (h : Domain Ω Γ)
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (he : f =ᵐ[volume.restrict Ω] g) : EqOn f g (closure Ω) := by
  have hi := Measure.eqOn_of_ae_eq he (hf.mono subset_closure) (hg.mono subset_closure)
    (by rw [h.isOpen.interior_eq]; exact subset_closure)
  intro x hx
  have : NeBot (𝓝[Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique ((hf x hx).tendsto.mono_left (nhdsWithin_mono x subset_closure))
    (((hg x hx).tendsto.mono_left (nhdsWithin_mono x subset_closure)).congr'
      (hi.symm.eventuallyEq_of_mem self_mem_nhdsWithin))

private theorem ext_unique (h : Domain Ω Γ) {f g : C(closure Ω,ℝ)}
    (he : ext f =ᵐ[volume.restrict Ω] ext g) : f = g := by
  apply ContinuousMap.ext
  intro x
  have hh := eq_of_ae h (ext_cont f) (ext_cont g) he x.property
  rwa [ext_mem f x.property,ext_mem g x.property] at hh

private theorem observed (h : Domain Ω Γ) (z : Scalar Ω) :
    ∃ f : C(closure Ω,ℝ), ext f =ᵐ[volume.restrict Ω] ⇑(potentialMap h z) := by
  obtain ⟨_,hp,_⟩ := potential_weak h z
  obtain ⟨U,hU⟩ := (order_zero h z).elliptic h hp
  obtain ⟨g,hg,he⟩ := h2_continuous h.isOpen h.bounded (h.smooth_graph 2) U
  refine ⟨⟨fun x => g (vectorEquiv x.val),hg.comp (vectorEquiv.continuous.comp
    continuous_subtype_val)⟩,?_⟩
  filter_upwards [(coord_volume h.isOpen).quasiMeasurePreserving.ae_eq_comp (he.symm.trans hU),
    ae_restrict_mem h.isOpen.measurableSet] with x hx hx'
  rw [ext_mem _ (subset_closure hx')]
  simpa only [Function.comp_apply,vectorEquiv.symm_apply_apply] using! hx

/-- Closed graph argument for the inverse Laplacian viewed as a map
into continuous functions on the closure. -/
theorem observation [CompactSpace (closure Ω)] (h : Domain Ω Γ) :
    ∃ P : Scalar Ω →L[ℝ] C(closure Ω,ℝ),
      ∀ z, ext (P z) =ᵐ[volume.restrict Ω] ⇑(potentialMap h z) := by
  choose F hF using observed h
  have ha (u v : Scalar Ω) : F (u+v) = F u + F v := by
    apply ext_unique h
    refine (hF _).trans ?_
    rw [map_add]
    filter_upwards [Lp.coeFn_add (potentialMap h u) (potentialMap h v),hF u,hF v,
      ae_restrict_mem h.isOpen.measurableSet] with x hx hu hv hi
    rw [hx,Pi.add_apply,← hu,← hv,ext_mem _ (subset_closure hi),
      ext_mem _ (subset_closure hi),ext_mem _ (subset_closure hi)]
    rfl
  have hs (a : ℝ) (u : Scalar Ω) : F (a • u) = a • F u := by
    apply ext_unique h
    refine (hF _).trans ?_
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul a (potentialMap h u),hF u,
      ae_restrict_mem h.isOpen.measurableSet] with x hx hu hi
    rw [hx,Pi.smul_apply,← hu,ext_mem _ (subset_closure hi),ext_mem _ (subset_closure hi)]
    rfl
  let L : Scalar Ω →ₗ[ℝ] C(closure Ω,ℝ) := ⟨⟨F,ha⟩,hs⟩
  have hc : Continuous L := by
    apply L.continuous_of_seq_closed_graph
    intro u z f hu hf
    have hl := ((potentialMap h).continuous.tendsto z).comp hu
    obtain ⟨σ,hσ,he⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
    apply ext_unique h
    refine EventuallyEq.trans ?_ (hF z).symm
    filter_upwards [he,ae_all_iff.mpr (fun n => hF (u (σ n))),
      ae_restrict_mem h.isOpen.measurableSet] with x hx hn hi
    let X : closure Ω := ⟨x,subset_closure hi⟩
    rw [ext_mem _ (subset_closure hi)]
    refine tendsto_nhds_unique
      ((((ContinuousMap.evalCLM ℝ X).continuous.tendsto f).comp hf).comp
        hσ.tendsto_atTop) (hx.congr ?_)
    intro n
    exact ((hn n).symm.trans (ext_mem _ X.property))
  exact ⟨⟨L,hc⟩,hF⟩

end SingleControl.Cone.Passive
