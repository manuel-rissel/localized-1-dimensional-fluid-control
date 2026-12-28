module
public import Boundary.HalfDivergence
public import Boundary.SmoothCutoff

/-!
# Localization of an additive identity on test functions

For an open cover by two sets, cut off the test in the first open set
while keeping it unchanged near the part of its support outside the
second. The remainder is supported inside the second open set.
-/
@[expose] public section
namespace LocalizedBoundary.Green
open Set Spatial Filter
open scoped Topology ContDiff

theorem localize (P : (Plane → ℝ) → Prop) (hz : P 0)
    (ha : ∀ f g : Plane → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      HasCompactSupport f → HasCompactSupport g → P f → P g → P (f + g))
    (hl : ∀ x : Plane, ∃ U ∈ 𝓝 x, ∀ f : Plane → ℝ, ContDiff ℝ ∞ f →
      HasCompactSupport f → tsupport f ⊆ U → P f)
    (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) : P f := by
  let Q := fun s : Set Plane => ∃ U : Set Plane, IsOpen U ∧ s ⊆ U ∧
    ∀ g : Plane → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U → P g
  suffices Q (tsupport f) by
    obtain ⟨_,_,hs,h⟩ := this
    exact h f hf hk hs
  apply hk.isCompact.induction_on (p := Q)
  · refine ⟨∅,isOpen_empty,Subset.rfl,?_⟩
    intro g _ _ hs
    have he : g = 0 := by
      funext x
      exact Function.notMem_support.mp fun hx => hs (subset_tsupport g hx)
    rwa [he]
  · rintro s t hst ⟨U,ho,ht,hu⟩
    exact ⟨U,ho,hst.trans ht,hu⟩
  · rintro s t ⟨U,ho,hs,hu⟩ ⟨V,ho',ht,hv⟩
    refine ⟨U ∪ V,ho.union ho',union_subset_union hs ht,?_⟩
    intro g hg hgk hsg
    have hsub : tsupport g ∩ Vᶜ ⊆ U := fun _ h => (hsg h.1).resolve_right h.2
    obtain ⟨W,hw,hW,hc,hkW⟩ := exists_open_between_and_isCompact_closure
      (hgk.isCompact.inter_right ho'.isClosed_compl) ho hsub
    obtain ⟨q,hq,hqk,hqs,he,he₀⟩ := smooth_restriction hkW ho hc hg.contDiffOn
    have hrest : tsupport (g - q) ⊆ V := by
      intro x hx
      by_contra hn
      revert hx
      apply notMem_tsupport_iff_eventuallyEq.mpr
      by_cases hm : x ∈ tsupport g
      · filter_upwards [hw.eventually_mem (hW ⟨hm,hn⟩)] with y hy
        exact sub_eq_zero.mpr (he (subset_closure hy)).symm
      · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hm] with y hy
        exact sub_eq_zero.mpr (hy.trans (he₀ y hy).symm)
    have hd := hg.sub hq
    have hcpt := hgk.sub hqk
    simpa only [add_sub_cancel] using
      ha q (g-q) hq hd hqk hcpt (hu q hq hqk hqs) (hv _ hd hcpt hrest)
  · intro x _
    obtain ⟨U,hu,hh⟩ := hl x
    obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp hu
    exact ⟨V,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx),V,ho,Subset.rfl,
      fun g hg hk' hs => hh g hg hk' (hs.trans hv)⟩

end LocalizedBoundary.Green
