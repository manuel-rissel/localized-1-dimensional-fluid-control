module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# A compact inverse on the closure of a range

For the gradient of a test function, precompactness of the set cut out
by the gradient seminorm gives both a Poincaré inequality and the compact
inclusion of the completion. A direct Hilbert space argument then proves
compactness of the adjoint, which solves the weak Dirichlet problem.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Metric Filter
open scoped Topology InnerProductSpace

section Inverse
variable {V E H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def completed (D : V →ₗ[ℝ] H) : V →ₗ[ℝ] D.range.topologicalClosure :=
  D.codRestrict D.range.topologicalClosure fun v =>
    D.range.le_topologicalClosure ⟨v, rfl⟩

theorem completed_dense (D : V →ₗ[ℝ] H) : DenseRange (completed D) := by
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have he : Subtype.val '' range (completed D) = (D.range : Set H) := by
    rw [← Set.range_comp]
    rfl
  rw [he]
  exact x.property

omit [CompleteSpace E] in
theorem bound_from_unit (D : V →ₗ[ℝ] H) (i : V →ₗᵢ[ℝ] E)
    (hs : TotallyBounded (i '' {v | ‖D v‖ ≤ 1})) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, ‖v‖ ≤ C * ‖D v‖ := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hs.isBounded
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC (i 0) ⟨0,by simp,rfl⟩)
  refine ⟨C+1, by linarith, ?_⟩
  intro v
  by_contra! h
  have hn : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) h
  let a := (C+1) / ‖v‖
  have ha : 0 < a := by unfold a; positivity
  have he : a * ‖v‖ = C + 1 := div_mul_cancel₀ _ hn.ne'
  have hu : ‖D (a • v)‖ ≤ 1 := by
    rw [map_smul,norm_smul,Real.norm_of_nonneg ha.le]
    exact (div_mul_eq_mul_div _ _ _).trans_le ((div_le_iff₀ hn).mpr (by rw [one_mul]; exact h.le))
  have hb := hC _ ⟨a • v, hu, rfl⟩
  rw [i.norm_map,norm_smul,Real.norm_of_nonneg ha.le,he] at hb
  linarith

theorem compact_inverse (D : V →ₗ[ℝ] H) (i : V →ₗᵢ[ℝ] E)
    (hs : TotallyBounded (i '' {v | ‖D v‖ ≤ 1})) :
    ∃ T : D.range.topologicalClosure →L[ℝ] E,
      (∀ v, T (completed D v) = i v) ∧ IsCompactOperator T := by
  obtain ⟨C,_,hc⟩ := bound_from_unit D i hs
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h := hc v
    simpa [hv] using h
  let e := LinearEquiv.ofInjective D hinj
  let T₀ := (i.toLinearMap.comp e.symm.toLinearMap).mkContinuous C (by
    intro x
    change ‖i (e.symm x)‖ ≤ C * ‖x‖
    rw [i.norm_map]
    have h := hc (e.symm x)
    rw [show D (e.symm x) = x.val from LinearEquiv.ofInjective_symm_apply D x] at h
    exact h)
  let j : D.range →ₗᵢ[ℝ] D.range.topologicalClosure :=
    ⟨Submodule.inclusion D.range.le_topologicalClosure, fun _ => rfl⟩
  have hd : DenseRange j := (completed_dense D).mono (by
    rintro _ ⟨v,rfl⟩
    exact ⟨e v, rfl⟩)
  let T := T₀.extend j.toContinuousLinearMap
  have he (v : V) : T (completed D v) = i v := by
    change T₀.extend j.toContinuousLinearMap (j.toContinuousLinearMap (e v)) = _
    rw [T₀.extend_eq (e := j.toContinuousLinearMap) hd j.isometry.isUniformInducing]
    exact congrArg i (e.symm_apply_apply v)
  refine ⟨T,he,?_⟩
  let K := closure (i '' {v | ‖D v‖ ≤ 1})
  have hk : IsCompact K :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hs.closure,isClosed_closure.isComplete⟩
  apply (isCompactOperator_iff_image_ball_subset_compact T.toLinearMap zero_lt_one).mpr
  refine ⟨K,hk,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hx' : ∀ᶠ z in 𝓝 x, z ∈ ball (0 : D.range.topologicalClosure) 1 :=
    isOpen_ball.mem_nhds hx
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (completed_dense D x)
  apply hk.isClosed.mem_of_tendsto (T.continuous.continuousAt.tendsto.comp ht)
  filter_upwards [ht.eventually hx'] with n hn
  obtain ⟨v,hv⟩ := hw n
  rw [← hv, mem_ball,dist_zero_right] at hn
  change T (w n) ∈ K
  rw [← hv,he]
  exact subset_closure ⟨v, hn.le, rfl⟩

end Inverse

open ContinuousLinearMap
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If T is compact, the adjoint maps the unit ball into a totally
bounded set. Control its distance by the distance after applying T. -/
theorem compact_adjoint (T : H →L[ℝ] E) (hT : IsCompactOperator T) :
    IsCompactOperator (adjoint T) := by
  let A := adjoint T
  let S := A '' closedBall (0:E) 1
  have hs : TotallyBounded (T '' S) := by
    have h := (A.lipschitzWith.isBounded_image (isBounded_closedBall (x := (0:E)) (r := 1)))
    exact (IsCompactOperator.isCompact_closure_image_of_bounded
      (f := T.toLinearMap) hT h).totallyBounded.subset subset_closure
  have hd (u : H) (hu : u ∈ S) (v : H) (hv : v ∈ S) :
      dist u v ^ 2 ≤ 2 * dist (T u) (T v) := by
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨y,hy,rfl⟩ := hv
    rw [mem_closedBall,dist_zero_right] at hx hy
    rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,← map_sub,← real_inner_self_eq_norm_sq]
    rw [show A = _ from (rfl : A = adjoint T),adjoint_inner_left]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (show ‖x-y‖ ≤ 2 from (norm_sub_le x y).trans (by linarith)) (norm_nonneg _))
  have hb : TotallyBounded S := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨t,ht,hf,hcover⟩ := Metric.finite_approx_of_totallyBounded hs (ε^2/2) (by positivity)
    have pre (z : t) : ∃ v ∈ S, T v = z := ht z.property
    choose f hmem hval using pre
    have : Finite t := hf
    refine ⟨range f, finite_range _, ?_⟩
    intro u hu
    obtain ⟨z,hz,huz⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem T hu))
    let a : t := ⟨z,hz⟩
    refine mem_iUnion₂.mpr ⟨f a, mem_range_self _, ?_⟩
    have h := hd u hu (f a) (hmem a)
    rw [hval] at h
    rw [mem_ball] at huz ⊢
    change _ ≤ 2 * dist (T u) z at h
    nlinarith
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall A.toLinearMap zero_lt_one).mpr
    (isCompact_iff_totallyBounded_isComplete.mpr ⟨hb.closure,isClosed_closure.isComplete⟩)

end LocalizedBoundary
