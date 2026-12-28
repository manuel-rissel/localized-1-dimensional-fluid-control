module
public import Boundary.Potential
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Escape across a strictly outward arc

At a contact the local defining function increases through zero.
If a later point were in the closed fluid, there would be an interior
point at or before it. The last noninterior time before that point
would then contradict the sign of the outward derivative.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Filter Spatial
open scoped Topology

private theorem outward_crossing {Ω Γ : Set Plane} {c : Chart Ω Γ} {u : Plane → Plane}
    (hu : ∀ y ∈ Ioo (1:ℝ) 2, 0 < Transit.dot (c.n y 0,c.n y 1) (u (c.ξ y)))
    {γ : ℝ → Plane} (hc : ∀ t, HasDerivAt γ (u (γ t)) t)
    {t : ℝ} (hw : γ t ∈ c.ξ '' Ioo (1:ℝ) 2) :
    (∀ᶠ s in 𝓝[<] t, γ s ∈ interior Ω) ∧ (∀ᶠ s in 𝓝[>] t, γ s ∉ Ω) := by
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt
  obtain ⟨y,hy,he⟩ := hw
  obtain ⟨ρ,hρ,hzero,_,hdef,hn⟩ := c.normal y ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hpos : 0 < fderiv ℝ ρ (c.ξ y) (u (c.ξ y)) := by
    have hv : 0 < Transit.dot (PotentialData.normal c y) (u (c.ξ y)) := hu y hy
    rw [PotentialData.deriv_normal hn] at hv
    exact pos_of_mul_pos_right hv (inv_nonneg.mpr (norm_nonneg _))
  rw [he] at hzero hdef hpos
  have deriv := (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hc t)
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp deriv
  constructor
  · filter_upwards [hl.eventually (lt_mem_nhds hpos),self_mem_nhdsWithin,
      ((hγ.tendsto t).eventually hdef.eventually_nhds).filter_mono nhdsWithin_le_nhds]
      with s hs hst hloc
    change 0 < slope (ρ ∘ γ) t s at hs
    rw [slope_def_field,Function.comp_apply,Function.comp_apply,hzero,sub_zero,div_pos_iff] at hs
    have hn : ρ (γ s) < 0 :=
      (hs.resolve_left fun h => (sub_neg.mpr hst).not_ge h.2.le).1
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hloc,hρ.continuous.continuousAt.eventually (gt_mem_nhds hn)]
      with z hz hz' using hz.mpr hz'
  · filter_upwards [hr.eventually (lt_mem_nhds hpos),self_mem_nhdsWithin,
      ((hγ.tendsto t).eventually hdef).filter_mono nhdsWithin_le_nhds]
      with s hs hst hloc
    change 0 < slope (ρ ∘ γ) t s at hs
    rw [slope_def_field,Function.comp_apply,Function.comp_apply,hzero,sub_zero,
      div_pos_iff_of_pos_right (sub_pos.mpr hst)] at hs
    exact fun hin => hs.not_ge (hloc.mp hin).le

theorem outward_arc {Ω Γ : Set Plane} {c : Chart Ω Γ} {u : Plane → Plane}
    (hu : ∀ y ∈ Ioo (1:ℝ) 2, 0 < Transit.dot (c.n y 0,c.n y 1) (u (c.ξ y)))
    {γ : ℝ → Plane} (hc : ∀ t, HasDerivAt γ (u (γ t)) t)
    {d : ℝ} (hd : 0 ≤ d) (hx : γ 0 ∉ Ω)
    (hwall : ∀ t ∈ Icc 0 d, γ t ∈ frontier Ω → γ t ∈ c.ξ '' Ioo (1:ℝ) 2) :
    ∀ t ∈ Ioc 0 d, γ t ∉ closure Ω := by
  rcases hd.eq_or_lt with rfl | _
  · simp
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt
  have outside (t : ℝ) (ht : t ∈ Icc 0 d) : γ t ∉ interior Ω := by
    intro hin
    have hk : IsCompact (Icc 0 t ∩ γ ⁻¹' (interior Ω)ᶜ) :=
      isCompact_Icc.inter_right (isOpen_interior.isClosed_compl.preimage hγ)
    obtain ⟨b,⟨hb,hout⟩,hmax⟩ := hk.exists_isMaxOn
      ⟨0,left_mem_Icc.mpr ht.1,fun h => hx (interior_subset h)⟩ continuousOn_id
    change γ b ∉ interior Ω at hout
    have hbt : b < t := lt_of_le_of_ne hb.2 fun h => hout (h.symm ▸ hin)
    have hr : ∀ᶠ s in 𝓝[>] b, γ s ∈ Ω := by
      filter_upwards [Ioc_mem_nhdsGT hbt] with s hs
      apply interior_subset
      exact by_contra fun h => hs.1.not_ge (hmax ⟨⟨hb.1.trans hs.1.le,hs.2⟩,h⟩)
    have hw : γ b ∈ frontier Ω :=
      ⟨mem_closure_of_tendsto ((hγ.tendsto b).mono_left nhdsWithin_le_nhds) hr,hout⟩
    obtain ⟨s,hs,hs'⟩ := (hr.and (outward_crossing hu hc (hwall b ⟨hb.1,hb.2.trans ht.2⟩ hw)).2).exists
    exact hs' hs
  intro t ht hcl
  have ht' : t ∈ Icc (0:ℝ) d := ⟨ht.1.le,ht.2⟩
  obtain ⟨s,hs,hs'⟩ := ((outward_crossing hu hc (hwall t ht' ⟨hcl,outside t ht'⟩)).1.and
    (Ico_mem_nhdsLT ht.1)).exists
  exact outside s ⟨hs'.1,hs'.2.le.trans ht.2⟩ hs

/-- At an endpoint of the arc, an exterior bound may initially be
nonstrict. Strict transversality at positive times removes equality. -/
theorem outward_arc_pos {Ω Γ : Set Plane} {c : Chart Ω Γ} {u : Plane → Plane}
    (hu : ∀ y ∈ Ioo (1:ℝ) 2, 0 < Transit.dot (c.n y 0,c.n y 1) (u (c.ξ y)))
    {γ : ℝ → Plane} (hc : ∀ t, HasDerivAt γ (u (γ t)) t)
    {d : ℝ} (hd : 0 ≤ d)
    (hwall : ∀ t ∈ Ioc 0 d, γ t ∈ frontier Ω → γ t ∈ c.ξ '' Ioo (1:ℝ) 2)
    (he : ∀ t ∈ Ioc 0 d, γ t ∉ Ω) : ∀ t ∈ Ioc 0 d, γ t ∉ closure Ω := by
  rcases hd.eq_or_lt with rfl | _
  · simp
  intro t ht hcl
  have hw : γ t ∈ frontier Ω := ⟨hcl,fun h => he t ht (interior_subset h)⟩
  obtain ⟨s,hs,hs'⟩ := ((outward_crossing hu hc (hwall t ht hw)).1.and
    (Ioo_mem_nhdsLT ht.1)).exists
  exact he s ⟨hs'.1,hs'.2.le.trans ht.2⟩ (interior_subset hs)

end LocalizedBoundary
