module
public import SingleControl.Core
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A compact connected interior subset covering almost all area -/
@[expose] public noncomputable section
namespace SingleControl.Lattice
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ K : Set Plane} {ε h : ℝ} {i j : Index} {x y : Plane}

theorem link_ball (dom : Domain Ω Γ) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ∃ r > 0, ∃ E : Set Plane, IsCompact E ∧ IsPreconnected E ∧
      x ∈ E ∧ Metric.ball y r ⊆ E ∧ E ⊆ Ω := by
  have : SimplyConnectedSpace Ω := dom.simplyConnected
  have hp : IsPathConnected Ω := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨p,hp⟩ := hp.joinedIn x hx y hy
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (dom.isOpen.mem_nhds hy)
  refine ⟨r,hr,range p ∪ Metric.closedBall y r,
    (isCompact_range p.continuous).union (isCompact_closedBall _ _),
    IsPreconnected.union y ⟨1,p.target⟩ (Metric.mem_closedBall_self hr.le)
      (isPreconnected_range p.continuous) (convex_closedBall _ _).isPreconnected,
    Or.inl ⟨0,p.source⟩,Metric.ball_subset_closedBall.trans subset_union_right,
    union_subset ?_ he⟩
  rintro _ ⟨t,rfl⟩
  exact hp t

/-- Enlarge any compact subset by finitely many short closed balls and
paths to a common point while staying a positive distance from the wall. -/
theorem enlarge (dom : Domain Ω Γ) (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ E : Set Plane, IsCompact E ∧ IsPreconnected E ∧ K ⊆ E ∧ E ⊆ Ω := by
  obtain ⟨z,hz⟩ := dom.nonempty
  choose r hr E hE hp hzE hb hΩ using fun x : K => link_ball dom hz (hs x.property)
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun x : K => Metric.ball x.val (r x))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr
      ⟨⟨x,hx⟩,Metric.mem_ball_self (hr _)⟩)
  refine ⟨⋃ i : ↥t, E i.val,isCompact_iUnion (fun i => hE _),
    isPreconnected_iUnion ⟨z,mem_iInter.mpr (fun i => hzE _)⟩ (fun i => hp _),
    ?_,iUnion_subset (fun i => hΩ _)⟩
  intro x hx
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hb i hx'⟩

theorem compact_core (dom : Domain Ω Γ) (he : 0 < ε) :
    ∃ E : Set Plane, IsCompact E ∧ IsPreconnected E ∧ E ⊆ Ω ∧
      volume (Ω \ E) < ENNReal.ofReal ε := by
  obtain ⟨K,hs,hk,h⟩ := dom.isOpen.measurableSet.exists_isCompact_sdiff_lt
    (μ := volume) dom.bounded.measure_lt_top.ne (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨E,hE,hp,hK,hΩ⟩ := enlarge dom hk hs
  exact ⟨E,hE,hp,hΩ,(measure_mono (sdiff_subset_sdiff_right hK)).trans_lt h⟩

end SingleControl.Lattice
