module

public import SingleControl.Theorems.CountingDensity

/-! # Continuation on the plane minus all periodic copies of the bad points -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter MeasureTheory FlowAnalysis ControlFoundations
open Planar.TorusCriterion Planar.Interior Shifts
open TorusSobolev (Sobolev)
open TorusFourier (Torus)
open LocalTorusForcing (toTorus toTorus_shift toTorus_surjective)
open TorusStress (Convections)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)

variable {O D : Set P} {L : periodicL2 →L[ℝ] ℝ} {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}

/-- Taking all lifts of the finite exceptional set deletes at most countably
many points of the plane. -/
theorem lifts_countable {S : Set Torus} (h : S.Finite) : (toTorus ⁻¹' S).Countable := by
  have hc (t : Torus) : (toTorus ⁻¹' {t}).Countable := by
    obtain ⟨p,rfl⟩ := toTorus_surjective t
    rw [PuncturedTorus.preimage_singleton]
    exact PuncturedLattice.poles_countable 1 p
  have hu : (⋃ t ∈ S, toTorus ⁻¹' {t}).Countable :=
    h.countable.biUnion (fun t _ => hc t)
  exact hu.mono (fun x hx => mem_iUnion₂.mpr ⟨toTorus x,hx,rfl⟩)

/-- A saturating disk at one lift gives a saturating disk of the same
radius at every lift of the point. -/
theorem saturation_lift {x : P} (hx : toTorus x ∉ exceptionalTorus E) :
    ∃ r, 0 < r ∧ 2*r < 1 ∧ Convections E (disk x r) := by
  obtain ⟨p,r,he,hr,hs,hl⟩ := not_not.mp hx
  obtain ⟨n,rfl⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles p x).mp he
  refine ⟨r,hr,hs,fun u hu hU => hl u hu (hU.trans ?_)⟩
  rintro t ⟨y,hy,rfl⟩
  refine ⟨y + Periodization.shift 1 n,?_,toTorus_shift y n⟩
  simpa only [disk,mem_ofPred_eq,add_sub_add_right_eq_sub] using hy

theorem overlap_density {p q : Four} (hp : Density L D p.eval) (hq : Density L O q.eval)
    (hd : IsOpen D) (ho : IsOpen O) (hn : (D ∩ O).Nonempty) : p.eval = q.eval := by
  obtain ⟨x,hx⟩ := hn
  have he := hp.unique hq hd ho p.continuous.locallyIntegrable q.continuous.locallyIntegrable
  exact overlap (f := p.eval) (x := x) ⟨D ∩ O,hx,hd.inter ho,EventuallyEq.rfl⟩
    ⟨D ∩ O,hx,hd.inter ho,he⟩

/-- The same polynomial represents the distribution at every regular point
of every period cell. The plane with the exceptional lifts deleted is connected. -/
theorem regular_density (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hL : ∀ f ∈ periodicVorticities hm E, L f = 0) (he : (exceptionalTorus E).Finite) :
    ∃ p : Four, ∀ x, toTorus x ∉ exceptionalTorus E →
      ∃ D : Set P, x ∈ D ∧ IsOpen D ∧ Density L D p.eval := by
  let S := toTorus ⁻¹' exceptionalTorus E
  have hn := (lifts_countable he).isConnected_compl_of_one_lt_rank
    PuncturedLattice.plane_rank_gt_one
  have h (x : ↥(Sᶜ)) : ∃ D : Set P, x.val ∈ D ∧ IsOpen D ∧ ∃ p : Four, Density L D p.eval := by
    obtain ⟨r,hr,hs,hl⟩ := saturation_lift (E := E) (x := x.val) x.property
    exact ⟨disk x.val r,(mem_disk hr).mpr (by simpa),disk_open _ _,
      saturated_density hm hc hL hr hs hl⟩
  choose U hx ho p hp using h
  have hloc : IsLocallyConstant (fun x => (p x).eval) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    refine ⟨Subtype.val ⁻¹' U x,(ho x).preimage continuous_subtype_val,hx x,?_⟩
    intro y hy
    exact overlap_density (hp y) (hp x) (ho y) (ho x) ⟨y.val,hx y,hy⟩
  let : PreconnectedSpace (↥(Sᶜ)) := Subtype.preconnectedSpace hn.isPreconnected
  obtain ⟨x,hx'⟩ := hn.nonempty
  refine ⟨p ⟨x,hx'⟩,fun y hy => ?_⟩
  let z : ↥(Sᶜ) := ⟨y,hy⟩
  exact ⟨U z,hx z,ho z,hloc.apply_eq_of_preconnectedSpace z ⟨x,hx'⟩ ▸ hp z⟩

end SingleControl.Counting
