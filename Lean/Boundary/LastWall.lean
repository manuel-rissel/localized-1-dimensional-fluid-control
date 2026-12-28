module
public import Boundary.Wall
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The last transverse wall contact

The last time outside the open fluid is a boundary time. To its right
the defining function is negative. A nonzero derivative at contact
therefore forces a strictly positive defining function on a left
interval, whose points lie outside the closed fluid.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial Set Filter
open scoped Topology ContDiff

/-- A simple zero with negative values to its right has positive values
immediately to its left. -/
private theorem positive_left {f : ℝ → ℝ} {t d : ℝ} (hf : HasDerivAt f d t)
    (hd : d ≠ 0) (ht : f t = 0) (h : ∀ᶠ s in 𝓝[>] t, f s < 0) :
    ∀ᶠ s in 𝓝[<] t, 0 < f s := by
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hf
  have hn : d < 0 := by
    refine lt_of_le_of_ne (le_of_tendsto hr ?_) hd
    filter_upwards [h,self_mem_nhdsWithin] with s hs hst
    rw [slope_def_field,ht,sub_zero]
    exact (div_neg_of_neg_of_pos hs (sub_pos.mpr hst)).le
  filter_upwards [hl.eventually (gt_mem_nhds hn),self_mem_nhdsWithin] with s hs hst
  change slope f t s < 0 at hs
  rw [slope_def_field,ht,sub_zero,div_neg_iff] at hs
  exact (hs.resolve_right fun h => (sub_neg.mpr hst).not_ge h.2.le).1

theorem last_wall {Ω : Set Plane} (ho : IsOpen Ω) {S : ℝ} (_hS : 0 < S)
    {γ : ℝ → Plane} (hc : Continuous γ) (hx : γ S ∈ Ω) (h₀ : γ 0 ∉ frontier Ω)
    (ht : ∀ t ∈ Icc 0 S, γ t ∈ frontier Ω → ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧
      (∀ᶠ y in 𝓝 (γ t), y ∈ Ω ↔ ρ y < 0) ∧
      HasDerivAt (ρ ∘ γ) (deriv (ρ ∘ γ) t) t ∧ deriv (ρ ∘ γ) t ≠ 0) :
    (∀ t ∈ Icc 0 S, γ t ∈ Ω) ∨
      ∃ t ∈ Icc 0 S, γ t ∈ frontier Ω ∧ (∀ s ∈ Ioc t S, γ s ∈ Ω) ∧
        ∃ a ∈ Icc 0 t, a < t ∧ ∀ s ∈ Ico a t, γ s ∉ closure Ω := by
  by_cases h : ∀ t ∈ Icc 0 S, γ t ∈ Ω
  · exact Or.inl h
  push Not at h
  obtain ⟨s,hs,hout⟩ := h
  have hk : IsCompact (Icc 0 S ∩ γ ⁻¹' Ωᶜ) :=
    isCompact_Icc.inter_right (ho.isClosed_compl.preimage hc)
  obtain ⟨t,⟨hT,hx'⟩,hmax⟩ := hk.exists_isMaxOn ⟨s,hs,hout⟩ continuous_id.continuousOn
  change γ t ∉ Ω at hx'
  have htS : t < S := lt_of_le_of_ne hT.2 fun he => hx' (he.symm ▸ hx)
  have hin (r : ℝ) (hr : r ∈ Ioc t S) : γ r ∈ Ω := by
    by_contra hn
    exact hr.1.not_ge (hmax ⟨⟨hT.1.trans hr.1.le,hr.2⟩,hn⟩)
  have hr : ∀ᶠ r in 𝓝[>] t, γ r ∈ Ω := Eventually.mono (Ioc_mem_nhdsGT htS) hin
  have hw : γ t ∈ frontier Ω :=
    ⟨mem_closure_of_tendsto ((hc.tendsto t).mono_left nhdsWithin_le_nhds) hr,
      fun hy => hx' (interior_subset hy)⟩
  have hpos : 0 < t := lt_of_le_of_ne hT.1 fun he => h₀ (he.symm ▸ hw)
  refine Or.inr ⟨t,hT,hw,hin,?_⟩
  obtain ⟨ρ,hρ,hdef,hd,hn⟩ := ht t hT hw
  have hright : ∀ᶠ r in 𝓝[>] t, (ρ ∘ γ) r < 0 := by
    filter_upwards [hr,((hc.tendsto t).eventually hdef).filter_mono nhdsWithin_le_nhds]
      with r hy hrho using hrho.mp hy
  have hl := positive_left hd hn (Chart.defining_zero hρ.continuous hw hdef) hright
  have hout : ∀ᶠ r in 𝓝[<] t, γ r ∉ closure Ω := by
    filter_upwards [hl,((hc.tendsto t).eventually hdef.eventually_nhds).filter_mono
      nhdsWithin_le_nhds] with r hp hr
    intro hcl
    obtain ⟨y,hy,hy',hpy⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually
      (hr.and ((hρ.continuous.tendsto (γ r)).eventually (lt_mem_nhds hp)))).exists
    exact (hy'.mp hy).not_ge hpy.le
  obtain ⟨a,ha,ha'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hout
  have hmax' : max 0 a < t := max_lt hpos ha
  exact ⟨max 0 a,⟨le_max_left _ _,hmax'.le⟩,hmax',
    fun _ h => ha' ⟨(le_max_right _ _).trans h.1,h.2⟩⟩

end LocalizedBoundary
