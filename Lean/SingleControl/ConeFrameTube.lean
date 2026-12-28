module
public import SingleControl.ConeFrameEmbedding

/-! # Construction of the full tubular collar and compact core -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
set_option maxHeartbeats 600000


variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {w : WallMotion dom} {L : ℝ} {f : Frame L}

variable {δ R : ℝ}

private def band (f : Frame L) (δ : ℝ) := f.map '' (univ ×ˢ Ioo (-δ) δ)
private def core (Ω : Set Plane) (f : Frame L) (δ : ℝ) := closure Ω \ band f δ

private theorem band_open (h : RegularDepth w f R) (hr : δ ≤ R) : IsOpen (band f δ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨s,d⟩,⟨-,hd⟩,rfl⟩
  have hj := h.jac s d ((abs_lt.mpr hd).le.trans hr)
  change f.map '' _ ∈ 𝓝 (f.chart s d)
  rw [← (frame_local_inverse _ hj).1]
  exact image_mem_map ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,hd⟩)

private theorem band_compact_cover (f : Frame L) (δ : ℝ) :
    band f δ ⊆ f.map '' (Icc 0 L ×ˢ Icc (-δ) δ) := by
  rintro _ ⟨⟨s,d⟩,⟨-,hd⟩,rfl⟩
  exact ⟨(toIcoMod f.length 0 s,d),⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' f.length s),
    Ioo_subset_Icc_self hd⟩,reduce_label f s d⟩

private theorem core_subset (r : WallOrbit w f) (hd : 0 < δ) : core Ω f δ ⊆ Ω := by
  rintro x ⟨hx,hb⟩
  by_contra hn
  have hw : x ∈ frontier Ω := ⟨hx,fun he => hn (interior_subset he)⟩
  rw [r.wall] at hw
  obtain ⟨s,rfl⟩ := hw
  exact hb ⟨(s,0),⟨mem_univ _,neg_lt_zero.mpr hd,hd⟩,f.at_wall _⟩

private theorem core_frontier (r : WallOrbit w f) (h : RegularDepth w f R)
    (hd : 0 < δ) (hr : δ ≤ R) :
    frontier (core Ω f δ) ⊆ range (fun s => f.chart s δ) := by
  have hc : IsCompact (core Ω f δ) := dom.bounded.isCompact_closure.diff (band_open h hr)
  rw [hc.isClosed.frontier_eq]
  rintro x ⟨hx,hi⟩
  have hxΩ := core_subset r hd hx
  let K := f.map '' (Icc 0 L ×ˢ Icc (-δ) δ)
  have hm : x ∈ K := by
    by_contra hn
    apply hi
    have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image f.cmap
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(dom.isOpen.sdiff hk.isClosed).mem_nhds ⟨hxΩ,hn⟩] with y hy
    exact ⟨subset_closure hy.1,fun hb => hy.2 (band_compact_cover f δ hb)⟩
  obtain ⟨⟨s,d⟩,⟨-,hd'⟩,rfl⟩ := hm
  have hd₀ := (h.side s d ((abs_le.mpr hd').trans hr)).mp hxΩ
  have he : d = δ := hd'.2.eq_or_lt.resolve_right fun hlt =>
    hx.2 ⟨(s,d),⟨mem_univ _,(neg_lt_zero.mpr hd).trans hd₀,hlt⟩,rfl⟩
  exact ⟨s,by rw [← he]; rfl⟩

private theorem core_part (r : WallOrbit w f) (h : RegularDepth w f R)
    (hd : 0 < δ) (hr : δ ≤ R) :
    Ω = f.map '' Pulse.Cartesian.strip L δ ∪ core Ω f δ := by
  apply Subset.antisymm
  · intro x hx
    by_cases hb : x ∈ band f δ
    · obtain ⟨⟨s,d⟩,⟨-,hd'⟩,rfl⟩ := hb
      have hd₀ := (h.side s d ((abs_lt.mpr hd').le.trans hr)).mp hx
      exact Or.inl ⟨(toIcoMod f.length 0 s,d),⟨toIcoMod_mem_Ico' f.length s,hd₀,hd'.2⟩,
        reduce_label f s d⟩
    exact Or.inr ⟨subset_closure hx,hb⟩
  · refine union_subset ?_ (core_subset r hd)
    rintro _ ⟨⟨s,d⟩,⟨-,hd'⟩,rfl⟩
    exact (h.side s d ((abs_of_pos hd'.1).trans_le (hd'.2.le.trans hr))).mpr hd'.1

private theorem core_disjoint (Ω : Set Plane) (f : Frame L) (hd : 0 < δ) :
    Disjoint (f.map '' Pulse.Cartesian.strip L δ) (core Ω f δ) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨s,d⟩,⟨-,hd'⟩,rfl⟩ hx
  exact hx.2 ⟨(s,d),⟨mem_univ _,(neg_lt_zero.mpr hd).trans hd'.1,hd'.2⟩,rfl⟩

/-- Every normalized wall orbit has a uniformly regular tubular collar
with injective coordinates, a compact core, and a regular inner seam. -/
theorem WallOrbit.tube (r : WallOrbit w f) :
    ∃ (E : Set Plane) (δ : ℝ), Tube f (closure Ω) E δ := by
  obtain ⟨R,hR⟩ := r.regular
  obtain ⟨S,hS,hi⟩ := r.embedding
  let δ := min 1 (min (R/2) S)
  have hd : 0 < δ := lt_min zero_lt_one (lt_min (half_pos hR.positive) hS)
  have hR' : 2*δ ≤ R := by linarith [(min_le_right (1:ℝ) _).trans (min_le_left (R/2) S)]
  have hr : δ ≤ R := by linarith
  have hs : δ ≤ S := (min_le_right _ _).trans (min_le_right _ _)
  have hw : frontier (closure Ω) = frontier Ω := by
    rw [isClosed_closure.frontier_eq,regular_open w,frontier,dom.isOpen.interior_eq]
  refine ⟨core Ω f δ,δ,dom.bounded.isCompact_closure,hd,min_le_left _ _,?_,hw.trans r.wall,
    ?_,?_,dom.bounded.isCompact_closure.diff (band_open hR hr),core_frontier r hR hd hr,
    (regular_open w).trans (core_part r hR hd hr),core_disjoint Ω f hd⟩
  · exact fun s d h => hR.jac s d ((abs_of_nonneg h.1).trans_le (h.2.trans hR'))
  · intro s d h
    rw [regular_open w]
    exact (hR.side s d ((abs_of_pos h.1).trans_le (h.2.trans hR'))).mpr h.1
  · refine hi.mono ?_
    intro z h
    exact ⟨h.1,(neg_lt_zero.mpr hS).le.trans h.2.1.le,h.2.2.le.trans hs⟩

/-- The full tubular geometry needed by the packet estimates is
available for each of the smooth domains in the control statement. -/
theorem tube_exists (h : Domain Ω Γ) :
    ∃ (L : ℝ) (f : Frame L) (A E : Set Plane) (δ : ℝ),
      interior A = Ω ∧ A = closure Ω ∧ Tube f A E δ := by
  obtain ⟨w⟩ := WallMotion.exists_motion h
  obtain ⟨L,f,r⟩ := frame_exists w
  obtain ⟨E,δ,ht⟩ := r.tube
  exact ⟨L,f,closure Ω,E,δ,regular_open w,rfl,ht⟩

end SingleControl.Cone.Rough
