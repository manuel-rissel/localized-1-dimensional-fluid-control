module
public import Planar.Approximation.Matching
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Test vorticities obtained after finite-dimensional projection -/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Planar.Approximation
open scoped InnerProductSpace

variable {X S Q : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [TopologicalSpace Q] [CompactSpace Q]
  {δ : ℝ}

/-- First approximate each centre of the net by an image of a test field.
Orthogonality is in the target norm, allowing even the velocity L² norm.
We only invert the reconstruction on the resulting finite subspace. -/
theorem projected_fields (i : S →L[ℝ] X) (hi : DenseRange i) (v : C(Q,X)) (hδ : 0 < δ) :
    ∃ (s : Set S) (w : C(Q,S)), s.Finite ∧ TestSet (range w) ∧
      ∀ p, dist (i (w p)) (v p) < δ ∧ i (w p) ∈ Submodule.span ℝ (i '' s) ∧
        ∀ y ∈ Submodule.span ℝ (i '' s), ⟪v p - i (w p),y⟫_ℝ = 0 := by
  classical
  obtain ⟨B,_,hb,hcover⟩ :=
    IsCompact.finite_cover_balls (isCompact_range v.continuous) (half_pos hδ)
  have near (x : B) : ∃ z : S, dist x.val (i z) < δ/2 := by
    obtain ⟨y,⟨z,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (hi x.val) _ (half_pos hδ)
    exact ⟨z,hy⟩
  choose z hz using near
  let s := range z
  let _ : Finite B := hb
  have hs : s.Finite := Set.finite_range z
  let U := Submodule.span ℝ (i '' s)
  let _ : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (hs.image i)
  have hu : U ≤ LinearMap.range i.toLinearMap := Submodule.span_le.mpr (image_subset_range i s)
  let e := stdOrthonormalBasis ℝ U
  choose u h using fun j => show ∃ y, i y = (e j).val from hu (e j).property
  let A (j : Fin (Module.finrank ℝ U)) : C(Q,ℝ) :=
    ⟨fun p => ⟪e j,U.orthogonalProjectionOnto (v p)⟫_ℝ,
      continuous_const.inner (U.orthogonalProjectionOnto.continuous.comp v.continuous)⟩
  let w := ∑ j, A j • ContinuousMap.const Q (u j)
  refine ⟨s,w,hs,⟨isCompact_range w.continuous, Submodule.span ℝ (range u),
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _), ?_⟩, fun p => ?_⟩
  · rintro _ ⟨p,rfl⟩
    simp only [w,ContinuousMap.sum_apply,ContinuousMap.smul_apply',ContinuousMap.const_apply]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (mem_range_self j))
  have he : i (w p) = U.starProjection (v p) := by
    have hp := congrArg U.subtype (e.sum_repr' (U.orthogonalProjectionOnto (v p)))
    simp only [map_sum,map_smul] at hp
    simp only [w,ContinuousMap.sum_apply,ContinuousMap.smul_apply',ContinuousMap.const_apply,
      map_sum,map_smul,h]
    exact hp
  rw [he]
  refine ⟨?_, (U.orthogonalProjectionOnto (v p)).property,fun y hy =>
    Submodule.starProjection_inner_eq_zero (v p) y (show y ∈ U from hy)⟩
  rw [dist_comm,U.dist_starProjection_eq_infDist]
  obtain ⟨x,hx,hn⟩ := mem_iUnion₂.mp (hcover (mem_range_self p))
  have hu' : i (z ⟨x,hx⟩) ∈ (U : Set X) :=
    Submodule.subset_span (mem_image_of_mem i (mem_range_self (f := z) (⟨x,hx⟩ : B)))
  exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hu') ((dist_triangle _ x _).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hn) (hz ⟨x,hx⟩)).trans_eq (add_halves δ)))

theorem orthogonal_lift (i : S →L[ℝ] X) (hi : DenseRange i) (v : C(Q,X)) (hδ : 0 < δ) :
    ∃ w : C(Q,S), TestSet (range w) ∧ ∀ p, dist (i (w p)) (v p) < δ := by
  obtain ⟨_,w,_,hK,hw⟩ := projected_fields i hi v hδ
  exact ⟨w,hK,fun p => (hw p).1⟩

/-- If a space carries its norm through a linear isometry into a real
inner-product space, project in that very norm. This avoids choosing a
second normed-space instance on a physical Sobolev subspace. -/
theorem lift_by_isometry {Y E : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Y →ₗᵢ[ℝ] E) (i : S →L[ℝ] Y) (hi : DenseRange i)
    (v : C(Q,Y)) (hδ : 0 < δ) :
    ∃ w : C(Q,S), TestSet (range w) ∧ ∀ p, dist (i (w p)) (v p) < δ := by
  let _ : InnerProductSpace ℝ Y := {
    toNormedSpace := inferInstance
    inner := fun x y => ⟪f x,f y⟫_ℝ
    norm_sq_eq_re_inner := fun x => by
      simpa only [f.norm_map] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) (f x))
    conj_inner_symm := fun x y => inner_conj_symm (𝕜 := ℝ) (f x) (f y)
    add_left := fun x y z => by rw [map_add,inner_add_left]
    smul_left := fun x y r => by rw [map_smul,inner_smul_left] }
  exact orthogonal_lift i hi v hδ

end SingleControl.Theorems
