module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedSpace

/-! # Finite smooth approximations to compact sets of initial velocities -/
@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedSpace

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace ForcedEvolution

attribute [local irreducible] TorusSobolev.HasOrder

theorem centers {K : Type*} [TopologicalSpace K] [CompactSpace K] {m : ℕ}
    (U : C(K,phase m)) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : K → SmoothField, (∀ p, v p ∈ solenoidalFields) ∧
      (Set.range v).Finite ∧ ∀ p, dist (U p).val (realize m (v p)) < ε := by
  let A := fun v : solenoidalFields => {p : K | dist (U p).val (realize m v.val) < ε}
  have ho : ∀ v, IsOpen (A v) := fun _ => isOpen_lt
    ((continuous_subtype_val.comp U.continuous).dist continuous_const) continuous_const
  have ha : univ ⊆ ⋃ v, A v := by
    intro p _
    have hp : (U p).val ∈ closure (smoothStates m : Set (Sobolev (m : ℝ))) := (U p).property
    obtain ⟨z,hz,hpz⟩ := Metric.mem_closure_iff.mp hp ε hε
    obtain ⟨v,hv,rfl⟩ := (mem_smoothStates_iff m _).mp hz
    exact mem_iUnion_of_mem (⟨v,hv⟩ : solenoidalFields) hpz
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover A ho ha
  have he : ∀ p, ∃ v : solenoidalFields, v ∈ s ∧ p ∈ A v := by
    intro p
    obtain ⟨v,hv⟩ := mem_iUnion.mp (hs (mem_univ p))
    obtain ⟨hvs,hvp⟩ := mem_iUnion.mp hv
    exact ⟨v,hvs,hvp⟩
  choose v hv he' using he
  exact ⟨fun p => (v p).val,fun p => (v p).property,
    (s.finite_toSet.image Subtype.val).subset (range_subset_iff.mpr
      (fun p => mem_image_of_mem _ (hv p))),he'⟩

end ControlFoundations.ForcedSpace
