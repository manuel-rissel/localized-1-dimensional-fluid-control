module
public import SingleControl.Rearrange

/-! # Interior and area preservation on the accepted set of paths -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Bracket
open Set Filter MeasureTheory
open scoped Topology ContDiff

variable {Ω Γ U E K C : Set Plane} {ψ : Plane → ℝ} {f : Plane → Plane}

-- The torsion argument from Planar.Interior.Transport, applied pointwise.
theorem regular_open (dom : Domain Ω Γ) : interior (closure Ω) ⊆ Ω := by
  intro x hx
  by_contra hn
  have hw : x ∈ frontier Ω := ⟨interior_subset hx,fun he => hn (interior_subset he)⟩
  obtain ⟨u,_,hzero,_,hp,hg⟩ := dom.torsion
  have hmin : IsLocalMin u x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    rw [hzero x hw]
    by_cases h : y ∈ Ω
    · exact (hp y h).le
    exact (hzero y ⟨hy,fun he => h (interior_subset he)⟩).ge
  exact hg x hw (by simp [Spatial.gradient,hmin.fderiv_eq_zero])

theorem flow_inside (dom : Domain Ω Γ) (g : Extension.Flow K ψ) (hg : g.Z ∈ sources Ω E)
    (ho : IsOpen U) (he : Disjoint U (frontier Ω ∩ E)) {x : Plane} {t : ℝ} (hx : x ∈ Ω)
    (hs : ∀ b : ℝ, |b| ≤ |t| → g.Φ b x ∈ U) : g.Φ t x ∈ Ω := by
  have hi : Icc (-|t|) |t| ×ˢ {x} ⊆ (joint g) ⁻¹' U := by
    rintro ⟨r,y⟩ ⟨hr,hy⟩
    change y = x at hy
    exact hy.symm ▸ hs r (abs_le.mpr hr)
  obtain ⟨V,W,_,hW,hv,hw,hs'⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton (ho.preimage g.joint.continuous) hi
  have hc : Continuous (g.Φ (-t)) := g.joint.continuous.comp
    (continuous_const.prodMk continuous_id)
  apply regular_open dom
  rw [mem_interior_iff_mem_nhds]
  have ht : g.Φ (-t) (g.Φ t x) ∈ Ω ∩ W := by
    rw [← g.group,neg_add_cancel,g.identity]
    exact ⟨hx,hw (mem_singleton _)⟩
  filter_upwards [hc.continuousAt.eventually ((dom.isOpen.inter hW).eventually_mem ht)] with y hy
  have h := invariant g dom hg ho he (t := t) (subset_closure hy.1)
    (fun r hr => @hs' (r,g.Φ (-t) y) ⟨hv (abs_le.mp hr),hy.2⟩)
  rwa [← g.group,add_neg_cancel,g.identity] at h

theorem word_inside (dom : Domain Ω Γ) (ho : IsOpen U) (he : Disjoint U (frontier Ω ∩ E))
    (hm : Moves (sources Ω E) U C f) :
    MapsTo f (C ∩ Ω) Ω := by
  induction hm with
  | stay => exact fun _ hx => hx.2
  | flow g hg t hs => exact fun x hx => flow_inside dom g hg ho he hx.2 (hs x hx.1)
  | comp _ _ hf hg => exact fun x hx => hg ⟨mem_image_of_mem _ hx.1,hf hx⟩

theorem word_area (hm : Moves (sources Ω E) U C f) :
    MeasurePreserving f volume volume := by
  induction hm with
  | stay => exact MeasurePreserving.id _
  | flow g hg t _ =>
    obtain ⟨s,_,_,ha⟩ := hg
    let w : Extension.Flow (closure Ω) s.ψ := {g with agree := fun _ hx => ha hx}
    exact (Switched.generator w le_rfl).area t
  | comp _ _ hf hg => exact hg.comp hf

end SingleControl.Chart
