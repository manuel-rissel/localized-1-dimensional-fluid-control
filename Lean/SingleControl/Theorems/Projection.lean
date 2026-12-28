module
public import SingleControl.Theorems.IncrementFamily
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Orthogonal projection onto the span of a finite net -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Increments
open Set SingleControl.UniformReturn
open scoped InnerProductSpace

variable {X R J : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [TopologicalSpace J] [CompactSpace J] {T a b ε : ℝ}
  {P : Clock X R T} {K : Set X} {g : Response J X R}

/-- The directions belong to the finite span of the range. The exact
orthogonality characterization also handles an empty index space. -/
theorem projected_net (Z : C(J,X)) (he : 0 < ε) :
    ∃ s : Set X, s.Finite ∧ s ⊆ range Z ∧
      ∃ (n : ℕ) (d : Fin n → X) (A : Fin n → C(J,ℝ)),
        (∀ i, d i ∈ Submodule.span ℝ s) ∧
        ∀ j, dist (∑ i, A i j • d i) (Z j) < ε ∧
          ∀ y ∈ Submodule.span ℝ s, ⟪Z j - ∑ i, A i j • d i, y⟫_ℝ = 0 := by
  classical
  obtain ⟨s,hs,hfin,hcover⟩ :=
    IsCompact.finite_cover_balls (isCompact_range Z.continuous) he
  let U := Submodule.span ℝ s
  let _ : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ hfin
  let e := stdOrthonormalBasis ℝ U
  let A (i : Fin (Module.finrank ℝ U)) : C(J,ℝ) :=
    ⟨fun j => ⟪e i,U.orthogonalProjectionOnto (Z j)⟫_ℝ,
      continuous_const.inner (U.orthogonalProjectionOnto.continuous.comp Z.continuous)⟩
  refine ⟨s,hfin,hs,_,fun i => (e i).val,A,fun i => (e i).property,fun j => ?_⟩
  have heq : ∑ i, A i j • (e i).val = U.starProjection (Z j) := by
    have h := congrArg U.subtype (e.sum_repr' (U.orthogonalProjectionOnto (Z j)))
    simp only [map_sum,map_smul] at h
    exact h
  rw [heq,dist_comm,U.dist_starProjection_eq_infDist]
  obtain ⟨x,hx,hn⟩ := mem_iUnion₂.mp (hcover (mem_range_self j))
  have hx' : x ∈ (U : Set X) := Submodule.subset_span hx
  exact ⟨lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hx') (Metric.mem_ball.mp hn),
    fun y hy => Submodule.starProjection_inner_eq_zero (Z j) y (show y ∈ U from hy)⟩

theorem Attain.projected (h : Attain P a b K g) (hK : IsCompact K)
    (Z : C(J,X)) (hz : ∀ j, Z j ∈ space P) :
    Attain P a b K (fun j q x => g j q x + Z j) := by
  apply attain_of_dense
  intro ε he
  obtain ⟨s,_,hs,n,d,A,hd,ha⟩ := projected_net Z he
  have hm : Submodule.span ℝ s ≤ space P := Submodule.span_le.mpr (hs.trans (range_subset_iff.mpr hz))
  refine ⟨_,h.sum hK Finset.univ d (fun i _ => hm (hd i)) A,fun j q x hx => ?_⟩
  simpa using (ha j).1

end SingleControl.Theorems.Increments
