module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FlowAccessibility

@[expose] public section

/-!
# A finite uniformly nondegenerate family from pointwise spanning

The original family may be infinite.  Continuity of the actual planar
determinants and compactness select finitely many of its members which
still span at every point.  The sum of their selected squared determinants
has a positive lower bound.  No finite spanning subfamily or quantitative
nondegeneracy is assumed.
-/

namespace FlowAnalysis.FiniteSpanning

open Set FlowAccessibility

variable {X I : Type*} [TopologicalSpace X]

theorem continuous_planeDet (Z W : X → Plane) (hZ : Continuous Z) (hW : Continuous W) :
    Continuous (fun x => planeDet (Z x) (W x)) :=
  (hZ.fst.mul hW.snd).sub (hZ.snd.mul hW.fst)

theorem det_nonzero_isOpen (Z W : X → Plane) (hZ : Continuous Z) (hW : Continuous W) :
    IsOpen {x | planeDet (Z x) (W x) ≠ 0} :=
  isOpen_ne.preimage (continuous_planeDet Z W hZ hW)

/-- Compactness chooses finitely many genuine pairs, each nondegenerate
on an open set, whose nondegeneracy sets cover the whole space. -/
theorem exists_finite_det_cover [CompactSpace X] (Z : I → X → Plane)
    (hZ : ∀ i, Continuous (Z i))
    (hspan : ∀ x, Submodule.span ℝ (Set.range (fun i => Z i x)) = ⊤) :
    ∃ pairs : Finset (I × I), ∀ x, ∃ p ∈ pairs, planeDet (Z p.1 x) (Z p.2 x) ≠ 0 := by
  classical
  let U : I × I → Set X := fun p => {x | planeDet (Z p.1 x) (Z p.2 x) ≠ 0}
  have hU : ∀ p, IsOpen (U p) := fun p => det_nonzero_isOpen _ _ (hZ p.1) (hZ p.2)
  have hcover : (Set.univ : Set X) ⊆ ⋃ p, U p := by
    intro x _
    obtain ⟨i, j, hij⟩ := exists_pair_det_ne_zero (fun i => Z i x) (hspan x)
    exact Set.mem_iUnion.mpr ⟨(i, j), hij⟩
  obtain ⟨pairs, hpairs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  refine ⟨pairs, fun x => ?_⟩
  have hx := hpairs (Set.mem_univ x)
  simpa only [Set.mem_iUnion, U, Set.mem_ofPred_eq, exists_prop] using hx

theorem span_eq_top_of_pair_mem (S : Submodule ℝ Plane) {u v : Plane}
    (hu : u ∈ S) (hv : v ∈ S) (hdet : planeDet u v ≠ 0) : S = ⊤ := by
  apply top_unique
  intro w _
  obtain ⟨p, hp⟩ := (twoFieldDerivative_bijective u v hdet).surjective w
  rw [← hp]
  exact S.add_mem (S.smul_mem p.1 hu) (S.smul_mem p.2 hv)

/-- The selected indices belong to the original family, so all original
localization, mean, or other profile properties are retained automatically. -/
theorem exists_finite_spanning_family [CompactSpace X] (Z : I → X → Plane)
    (hZ : ∀ i, Continuous (Z i))
    (hspan : ∀ x, Submodule.span ℝ (Set.range (fun i => Z i x)) = ⊤) :
    ∃ indices : Finset I, ∀ x,
      Submodule.span ℝ ((fun i => Z i x) '' (indices : Set I)) = ⊤ := by
  classical
  obtain ⟨pairs, hpairs⟩ := exists_finite_det_cover Z hZ hspan
  let indices := pairs.image Prod.fst ∪ pairs.image Prod.snd
  refine ⟨indices, fun x => ?_⟩
  obtain ⟨p, hp, hdet⟩ := hpairs x
  apply span_eq_top_of_pair_mem _ (u := Z p.1 x) (v := Z p.2 x) _ _ hdet
  · apply Submodule.subset_span
    exact ⟨p.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩), rfl⟩
  · apply Submodule.subset_span
    exact ⟨p.2, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩), rfl⟩

noncomputable def determinantWeight (Z : I → X → Plane) (pairs : Finset (I × I))
    (x : X) : ℝ := ∑ p ∈ pairs, (planeDet (Z p.1 x) (Z p.2 x)) ^ 2

theorem determinantWeight_continuous (Z : I → X → Plane) (hZ : ∀ i, Continuous (Z i))
    (pairs : Finset (I × I)) : Continuous (determinantWeight Z pairs) := by
  unfold determinantWeight
  apply continuous_finsetSum
  intro p _
  exact (continuous_planeDet _ _ (hZ p.1) (hZ p.2)).pow 2

omit [TopologicalSpace X] in
theorem determinantWeight_pos (Z : I → X → Plane) (pairs : Finset (I × I))
    (x : X) (hcover : ∃ p ∈ pairs, planeDet (Z p.1 x) (Z p.2 x) ≠ 0) :
    0 < determinantWeight Z pairs x := by
  obtain ⟨p, hp, hdet⟩ := hcover
  apply lt_of_lt_of_le (sq_pos_of_ne_zero hdet)
  exact Finset.single_le_sum (fun q _ => sq_nonneg (planeDet (Z q.1 x) (Z q.2 x))) hp

/-- The finite determinant certificate has a positive minimum, including
the harmless case of an empty compact space. -/
theorem exists_uniform_det_cover [CompactSpace X] (Z : I → X → Plane)
    (hZ : ∀ i, Continuous (Z i))
    (hspan : ∀ x, Submodule.span ℝ (Set.range (fun i => Z i x)) = ⊤) :
    ∃ pairs : Finset (I × I), ∃ c : ℝ, 0 < c ∧
      (∀ x, ∃ p ∈ pairs, planeDet (Z p.1 x) (Z p.2 x) ≠ 0) ∧
      ∀ x, c ≤ determinantWeight Z pairs x := by
  obtain ⟨pairs, hpairs⟩ := exists_finite_det_cover Z hZ hspan
  by_cases hne : (Set.univ : Set X).Nonempty
  · obtain ⟨x, _, hmin⟩ := isCompact_univ.exists_isMinOn hne
      (determinantWeight_continuous Z hZ pairs).continuousOn
    exact ⟨pairs, determinantWeight Z pairs x, determinantWeight_pos Z pairs x (hpairs x),
      hpairs, fun y => hmin (Set.mem_univ y)⟩
  · exact ⟨pairs, 1, by norm_num, hpairs, fun x => (hne ⟨x, Set.mem_univ x⟩).elim⟩

end FlowAnalysis.FiniteSpanning
