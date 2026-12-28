module
public import Planar.Approximation.Matching
public import ControlFoundations.Families
public import SingleControl.InteriorMatching

/-! # Compact families in the free terminal step -/

@[expose] public noncomputable section
namespace SingleControl
open Set ControlFoundations Planar.Approximation
open scoped Topology
set_option maxHeartbeats 1800000

/-- Approximate a compact family through a dense linear map with one
common finite-dimensional subspace of the source. -/
theorem finite_lift {S X : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (i : S →L[ℝ] X) (hi : DenseRange i) {K : Type} [MetricSpace K] [CompactSpace K]
    (V : C(K,X)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : C(K,S), TestSet (range w) ∧ ∀ p, dist (i (w p)) (V p) < δ := by
  classical
  obtain ⟨s,a,ha⟩ := Families.finite_combination_approximation (range i) hi V δ hδ
  choose u hu using fun d : s => (d.val : range i).property
  let w := ∑ d : s, a d • ContinuousMap.const K (u d)
  refine ⟨w, ⟨isCompact_range w.continuous, Submodule.span ℝ (range u),
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _), ?_⟩, ?_⟩
  · rintro _ ⟨p,rfl⟩
    simp only [w,ContinuousMap.sum_apply,ContinuousMap.smul_apply',ContinuousMap.const_apply]
    exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (mem_range_self d))
  · intro p
    have h := (ContinuousMap.dist_lt_iff hδ).mp ha p
    simpa only [w,ContinuousMap.sum_apply,ContinuousMap.smul_apply',ContinuousMap.const_apply,
      map_sum,map_smul,hu] using h

/-- Compact-family version of the final free evolution step in
Proposition 3.3. The comparison time is chosen before the accuracy at
the switch. -/
theorem dense_of_uniform {S X : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {H Y : Type} [MetricSpace H] [MetricSpace Y]
    {T : ℝ} (i : S →L[ℝ] X) (hi : DenseRange i)
    (j : X → Y) (hj : Isometry j)
    (comparison : ℝ → C(S,H)) (before : ℝ → Set H) (attainable : Set X)
    (hshort : ∀ D : Set S, IsCompact D → ∀ η : ℝ, 0 < η →
      ∃ b ∈ Ioo 0 T, ∃ A : C(H,Y),
        (∀ w ∈ D, dist (A (comparison b w)) (j (i w)) < η) ∧
        (∀ z ∈ before b, ∃ x ∈ attainable, j x = A z))
    (hu : Uniform T comparison before) : DenseFamilies attainable := by
  intro K _ _ V δ hδ
  have hh := half_pos hδ
  obtain ⟨w,hD,hw⟩ := finite_lift i hi V hh
  let D := range w
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD.1
  let wk : C(K,D) := ⟨fun p => ⟨w p,p,rfl⟩,w.continuous.subtype_mk _⟩
  have hq := half_pos hh
  obtain ⟨b,hb,A,ha,hjoin⟩ := hshort D hD.1 _ hq
  let Z : C(D,H) := ⟨fun z => comparison b z,(comparison b).continuous.comp continuous_subtype_val⟩
  have hc : Continuous (fun U : C(D,H) => A.comp U) :=
    ContinuousMap.continuous_postcomp A
  obtain ⟨γ,hγ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := Z)) _ hq
  obtain ⟨U,hU⟩ := hu b hb D hD γ hγ
  have hclose : dist (A.comp U) (A.comp Z) < δ/2/2 :=
    hd ((ContinuousMap.dist_lt_iff hγ).mpr (fun z => (hU z).2))
  choose y hy he using fun z => hjoin (U z) (hU z).1
  have hc' : Continuous y := hj.isEmbedding.continuous_iff.mpr
    ((A.comp U).continuous.congr fun z => (he z).symm)
  refine ⟨⟨y ∘ wk,hc'.comp wk.continuous⟩,fun p => hy (wk p),fun p => ?_⟩
  change ‖y (wk p) - V p‖ < δ
  rw [← dist_eq_norm]
  have hδ' : dist (y (wk p)) (i (w p)) < δ/2 := by
    rw [← hj.dist_eq,he]
    exact (dist_triangle _ (A (Z (wk p))) _).trans_lt
      ((add_lt_add ((ContinuousMap.dist_lt_iff hq).mp hclose (wk p))
        (ha (w p) (wk p).property)).trans_eq (add_halves _))
  exact (dist_triangle _ (i (w p)) _).trans_lt ((add_lt_add hδ' (hw p)).trans_eq (add_halves _))

end SingleControl
