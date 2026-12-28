module
public import SingleControl.MirrorArclength
public import SingleControl.InletCombination
public import SingleControl.SignedClasses

/-! # Pointwise reflection of the two wall profiles

The normal and preservation of arclength measure follow from pointwise
symmetry. Positivity of each density precludes exchanging the two arcs. -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter MeasureTheory
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open scoped Topology ContDiff
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {S : Mirror} {p : Densities c} {φ : ℝ → ℝ}
local notation "R" => Planar.ArcControl.region c

/-- The two open arcs are exactly the nonzero set of the normal datum. -/
structure Geometric (S : Mirror) (p : Densities c) (φ : ℝ → ℝ) : Prop where
  maps : MapsTo S.act Ω Ω
  pointwise : ∀ x ∈ Planar.ArcControl.region c, ∃ y ∈ Planar.ArcControl.region c,
    c.ξ y = S.act (c.ξ x) ∧ flux p y = flux p x ∧ φ y = -φ x

private theorem interval_preserving {a b : ℝ} {τ : ℝ → ℝ}
    (h : ∀ y ∈ Ioo a b, τ y = a+b-y) :
    Measure.map τ (volume.restrict (Ioo a b)) = volume.restrict (Ioo a b) := by
  have he : (fun t => a+b-t) ⁻¹' Ioo a b = Ioo a b := by
    ext t
    simp only [mem_preimage,mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hm := (volume.measurePreserving_sub_left (a+b)).restrict_preimage
    (measurableSet_Ioo (a := a) (b := b))
  rw [he] at hm
  exact (Measure.map_congr ((ae_restrict_mem measurableSet_Ioo).mono h)).trans hm.map_eq

open Classical in
def flip (c : Arcs Ω Γ) (x : ℝ) : ℝ :=
  if x ∈ Ioo 0 c.L then c.L - x else c.d + c.e - x

private theorem disjoint_arcs (c : Arcs Ω Γ) : Disjoint (Ioo 0 c.L) (Ioo c.d c.e) :=
  disjoint_left.mpr fun _ ha hb => (ha.2.trans c.gap).not_ge hb.1.le

theorem flip_in {x : ℝ} (hx : x ∈ Ioo 0 c.L) : flip c x = c.L-x := ite_eq_left hx

theorem flip_out {x : ℝ} (hx : x ∈ Ioo c.d c.e) : flip c x = c.d+c.e-x :=
  ite_eq_right (disjoint_left.mp (disjoint_arcs c).symm hx)

theorem flip_preserving (c : Arcs Ω Γ) :
    MeasurePreserving (flip c) (volume.restrict (Planar.ArcControl.region c))
      (volume.restrict (Planar.ArcControl.region c)) := by
  have hm : Measurable (flip c) := by
    unfold flip
    exact Measurable.ite measurableSet_Ioo (measurable_const.sub measurable_id)
      (measurable_const.sub measurable_id)
  refine ⟨hm,?_⟩
  have hin : ∀ y ∈ Ioo 0 c.L, flip c y = 0+c.L-y := fun y hy => by rw [zero_add,flip_in hy]
  have hout : ∀ y ∈ Ioo c.d c.e, flip c y = c.d+c.e-y := fun _ hy => flip_out hy
  rw [Planar.ArcControl.region,Measure.restrict_union (disjoint_arcs c) measurableSet_Ioo,
    Measure.map_add _ _ hm,interval_preserving hin,interval_preserving hout]

private theorem different_sign {x y : ℝ} (hx : x ∈ Ioo 0 c.L) (hy : y ∈ Ioo c.d c.e) :
    flux p x ≠ flux p y := by
  rw [flux_in p hx,flux_out p hy]
  exact ((neg_neg_of_pos (p.in_pos x hx)).trans (p.out_pos y hy)).ne

theorem Geometric.arclength (h : Geometric S p φ) :
    ∀ x ∈ R, flip c x ∈ R ∧ c.ξ (flip c x) = S.act (c.ξ x) ∧
      flux p (flip c x) = flux p x ∧ φ (flip c x) = -φ x := by
  choose! τ hτ he hf hp using h.pointwise
  have hi : MapsTo τ (Ioo 0 c.L) (Ioo 0 c.L) := by
    intro x hx
    exact (hτ x (.inl hx)).resolve_right fun h' => different_sign hx h' (hf x (.inl hx)).symm
  have ho : MapsTo τ (Ioo c.d c.e) (Ioo c.d c.e) := by
    intro x hx
    exact (hτ x (.inr hx)).resolve_left fun h' => different_sign h' hx (hf x (.inr hx))
  have ei := reverse_arc h.maps c.pos subset_union_left hi (fun y hy => he y (.inl hy))
  have eo := reverse_arc h.maps c.length_pos subset_union_right ho (fun y hy => he y (.inr hy))
  intro x hx
  have e : flip c x = τ x := by
    rcases hx with hh|hh
    · rw [flip_in hh,ei x hh,zero_add]
    · rw [flip_out hh,eo x hh]
  rw [e]
  exact ⟨hτ x hx,he x hx,hf x hx,hp x hx⟩

theorem Geometric.symmetric (h : Geometric S p φ) : Symmetric S p φ := by
  refine ⟨h.maps,flip c,flip_preserving c,fun x hx => ?_⟩
  obtain ⟨hy,he,hf,hp⟩ := h.arclength x hx
  exact ⟨hy,he,normal_image h.maps hx hy he,hf,hp⟩

theorem Symmetric.geometric (h : Symmetric S p φ) : Geometric S p φ := by
  obtain ⟨τ,_,he⟩ := h.arcs
  refine ⟨h.maps,fun x hx => ?_⟩
  obtain ⟨hy,he',_,hf,hp⟩ := he x hx
  exact ⟨τ x,hy,he',hf,hp⟩

theorem Geometric.parity (h : Geometric S p φ) (ht : Trace c φ) :
    (∀ x, p.u (c.L-x) = p.u x) ∧ (∀ x, φ (c.L-x) = -φ x) := by
  suffices ∀ x, p.u (c.L-x) = p.u x ∧ φ (c.L-x) = -φ x from
    ⟨fun x => (this x).1,fun x => (this x).2⟩
  intro x
  by_cases hx : x ∈ Ioo 0 c.L
  · have hy : c.L-x ∈ Ioo 0 c.L := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
    obtain ⟨_,_,hf,hp⟩ := h.arclength x (.inl hx)
    rw [flip_in hx,flux_in _ hy,flux_in _ hx,neg_inj] at hf
    rw [flip_in hx] at hp
    exact ⟨hf,hp⟩
  · have hy : c.L-x ∉ Ioo 0 c.L := fun h =>
      hx ⟨by linarith [h.2],by linarith [h.1]⟩
    rw [p.in_off _ hy,p.in_off _ hx,ht.off _ hy,ht.off _ hx,neg_zero]
    exact ⟨rfl,rfl⟩

theorem no_mirror (ht : Trace c φ) (h : InletTest p φ) : ¬ ∃ S, Geometric S p φ :=
  fun ⟨_,hs⟩ => h.2 (hs.parity ht)

theorem moment_exclusion (ht : Trace c φ) (hm : moment p φ ≠ 0) :
    Overlap p φ ∧ ¬ ∃ S, Geometric S p φ :=
  ⟨overlap_of_moment p ht hm,no_mirror ht (test_of_moment ht hm)⟩

end SingleControl.Reflection
