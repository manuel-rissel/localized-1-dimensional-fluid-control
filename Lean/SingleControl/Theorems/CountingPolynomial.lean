module

public import Planar.InteriorProof.PropPatch
public import SingleControl.FoldPunctured

/-! # Continuing a local four-moment polynomial across a punctured domain -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter MeasureTheory LocalizedBoundary.Spatial Planar.Interior
open scoped Topology

variable {Ω S : Set Plane} {f : Plane → ℝ} {p q : Four} {x : Plane}

/-- Centers with a neighborhood on which the polynomial agrees almost
everywhere with the given scalar function. -/
def agreement (f : Plane → ℝ) (p : Four) : Set Plane :=
  {x | ∃ D : Set Plane, x ∈ D ∧ IsOpen D ∧ f =ᵐ[volume.restrict D] p.eval}

theorem agreement_open (f : Plane → ℝ) (p : Four) : IsOpen (agreement f p) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨D,hx,ho,he⟩
  exact mem_of_superset (ho.mem_nhds hx) (fun y hy => ⟨D,hy,ho,he⟩)

/-- An overlap gives equality of the polynomial functions on the whole plane. -/
theorem overlap (hp : x ∈ agreement f p) (hq : x ∈ agreement f q) : p.eval = q.eval := by
  obtain ⟨D,hx,ho,he⟩ := hp
  obtain ⟨B,hy,hb,hg⟩ := hq
  have h₁ : p.eval =ᵐ[volume.restrict (D ∩ B)] f :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left he.symm
  have h₂ : f =ᵐ[volume.restrict (D ∩ B)] q.eval :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hg
  have h := h₁.trans h₂
  have h' := Measure.eqOn_open_of_ae_eq h (ho.inter hb)
    p.continuous.continuousOn q.continuous.continuousOn
  have heq := p.analytic.eqOn_of_preconnected_of_eventuallyEq q.analytic
    isPreconnected_univ (mem_univ x) (by
      filter_upwards [(ho.inter hb).mem_nhds ⟨hx,hy⟩] with y hy using h' hy)
  exact funext fun y => heq (mem_univ y)

/-- Connectedness fixes the polynomial. A countable subcover keeps the
union of exceptional null sets null, even for a noncompact domain. -/
theorem polynomial_cover (hc : IsPreconnected Ω)
    (hl : ∀ x ∈ Ω, ∃ p, x ∈ agreement f p) :
    ∃ p : Four, f =ᵐ[volume.restrict Ω] p.eval := by
  rcases Ω.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨⟨0,0,0,0⟩,by simp [h,Filter.EventuallyEq]⟩
  obtain ⟨p,hp⟩ := hl x hx
  let B := {y | ∃ q : Four, q.eval ≠ p.eval ∧ y ∈ agreement f q}
  have hb : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q,hq,hy⟩
    exact mem_of_superset ((agreement_open f q).mem_nhds hy) (fun z hz => ⟨q,hq,hz⟩)
  have hh : Ω ⊆ agreement f p := by
    refine hc.subset_left_of_subset_union (agreement_open f p) hb ?_ ?_ ⟨x,hx,hp⟩
    · apply Set.disjoint_left.mpr
      rintro y hy ⟨q,hq,h⟩
      exact hq (overlap h hy)
    intro y hy
    obtain ⟨q,hq⟩ := hl _ hy
    by_cases he : q.eval = p.eval
    · obtain ⟨D,hD,ho,he'⟩ := hq
      exact Or.inl ⟨D,hD,ho,he ▸ he'⟩
    exact Or.inr ⟨q,he,hq⟩
  have : Nonempty Ω := ⟨⟨x,hx⟩⟩
  choose D hD ho he using fun y : Ω => show ∃ U : Set Plane,
    y.val ∈ U ∧ IsOpen U ∧ f =ᵐ[volume.restrict U] p.eval from hh y.property
  have hcov : Ω ⊆ ⋃ i, D i := fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hD ⟨y,hy⟩⟩
  obtain ⟨j,hj⟩ := (HereditarilyLindelofSpace.isLindelof Ω).indexed_countable_subcover D ho hcov
  exact ⟨p,ae_restrict_of_ae_restrict_of_subset hj
    ((ae_eq_restrict_iUnion_iff _ _ _).mpr (fun n => he (j n)))⟩

theorem polynomial_off_countable (hc : IsPreconnected (Ω \ S)) (hs : S.Countable)
    (hl : ∀ x ∈ Ω \ S, ∃ p, x ∈ agreement f p) :
    ∃ p : Four, f =ᵐ[volume.restrict Ω] p.eval := by
  have he : Ω \ S =ᵐ[volume] Ω := by
    have h : ∀ᵐ x ∂volume, x ∉ S := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hs.measure_zero volume
    filter_upwards [h] with x hx
    exact propext (by simp [hx])
  rw [← Measure.restrict_congr_set he]
  exact polynomial_cover hc hl

end SingleControl.Counting
