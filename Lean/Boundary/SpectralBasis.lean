module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A Hilbert basis for a compact positive operator

Assemble Mathlib's orthogonal eigenspaces into a single Hilbert basis.
Finite approximation of the image of the unit ball shows that the
reciprocal eigenvalues escape every bounded interval, with multiplicity.
This also proves countability without a separability hypothesis.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary.Spectral

open Set Filter Module.End Metric
open scoped InnerProductSpace Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →L[ℝ] E}

theorem eigenbasis (hc : IsCompactOperator A) (hs : A.IsSymmetric) :
    ∃ (ι : Type) (e : HilbertBasis ι ℝ E) (μ : ι → ℝ), ∀ i, A (e i) = μ i • e i := by
  let V := eigenspace A.toLinearMap
  have (t : ℝ) : CompleteSpace (V t) := by
    have : IsClosed (V t : Set E) := A.isClosed_eigenspace t
    exact IsClosed.completeSpace_coe
  choose I b _ using fun t => exists_hilbertBasis ℝ (V t)
  let ι := Σ t, I t
  let v : ι → E := fun i => (b i.1 i.2).val
  have ho : Orthonormal ℝ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun t => ⇑(b t)) (fun t => (b t).orthonormal)
  have hd : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs,
      ← Submodule.iInf_orthogonal,Submodule.mem_iInf]
    intro t
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
    apply ((b t).hasSum_orthogonalProjectionOnto x).unique
    have hz (j : I t) : ⟪(b t j).val,x⟫_ℝ = 0 :=
      hx _ (Submodule.subset_span (mem_range_self (f := v) ⟨t,j⟩))
    simp only [hz,zero_smul]
    exact hasSum_zero
  refine ⟨ι,HilbertBasis.mkOfOrthogonalEqBot ho hd,Sigma.fst,?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact fun i => mem_eigenspace_iff.mp (b i.1 i.2).property

omit [CompleteSpace E] in
theorem diagonal_limit {ι : Type} (hc : IsCompactOperator A) (e : HilbertBasis ι ℝ E) :
    Tendsto (fun i => ⟪e i, A (e i)⟫_ℝ) cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨s,_,hs,hcover⟩ := Metric.finite_approx_of_totallyBounded
    (IsCompactOperator.isCompact_closure_image_closedBall (f := A.toLinearMap) hc 1).totallyBounded
    (ε/2) (half_pos hε)
  have hall : ∀ᶠ i in cofinite, ∀ z ∈ s, ‖⟪e i,z⟫_ℝ‖ < ε/2 := by
    rw [eventually_all_finite hs]
    intro z _
    have hl := (e.hasSum_repr z).summable.tendsto_cofinite_zero
    filter_upwards [hl.eventually (ball_mem_nhds _ (half_pos hε))] with i hi
    simpa only [mem_ball,dist_zero_right,norm_smul,e.repr_apply_apply,
      e.orthonormal.norm_eq_one,mul_one] using hi
  filter_upwards [hall] with i hi
  have ha : A (e i) ∈ closure (A '' closedBall (0:E) 1) :=
    subset_closure ⟨e i,by simp [mem_closedBall,e.orthonormal.norm_eq_one],rfl⟩
  obtain ⟨z,hz,hd⟩ := mem_iUnion₂.mp (hcover ha)
  rw [mem_ball,dist_eq_norm] at hd
  rw [dist_zero_right,← sub_add_cancel (A (e i)) z,inner_add_right]
  refine (norm_add_le _ _).trans_lt ?_
  have hu := norm_inner_le_norm (𝕜 := ℝ) (e i) (A (e i) - z)
  rw [e.orthonormal.norm_eq_one,one_mul] at hu
  exact (add_lt_add (hu.trans_lt hd) (hi z hz)).trans_eq (add_halves ε)

theorem countable_of_escape {ι : Type} {l : ι → ℝ} (hl : Tendsto l cofinite atTop) :
    Countable ι := by
  have hf (n : ℕ) : {i | ¬(n:ℝ) ≤ l i}.Finite :=
    eventually_cofinite.mp (hl.eventually (eventually_ge_atTop _))
  apply countable_univ_iff.mp
  apply (Set.countable_iUnion (fun n => (hf n).countable)).mono
  intro i _
  obtain ⟨n,hn⟩ := exists_nat_gt (l i)
  exact mem_iUnion.mpr ⟨n,not_le.mpr hn⟩

theorem positive_basis (hc : IsCompactOperator A) (hs : A.IsSymmetric)
    (hp : ∀ x : E, x ≠ 0 → 0 < ⟪x,A x⟫_ℝ) :
    ∃ (ι : Type) (e : HilbertBasis ι ℝ E) (l : ι → ℝ),
      Countable ι ∧ Tendsto l cofinite atTop ∧ ∀ i, 0 < l i ∧ A (e i) = (l i)⁻¹ • e i := by
  obtain ⟨ι,e,μ,he⟩ := eigenbasis hc hs
  have hd (i : ι) : ⟪e i,A (e i)⟫_ℝ = μ i := by
    rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one]
    simp
  have hpos (i : ι) : 0 < μ i := (hp _ (e.orthonormal.ne_zero i)).trans_eq (hd i)
  have ht : Tendsto μ cofinite (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(diagonal_limit hc e).congr hd,Eventually.of_forall hpos⟩
  have hl := tendsto_inv_nhdsGT_zero.comp ht
  refine ⟨ι,e,fun i => (μ i)⁻¹,countable_of_escape hl,hl,fun i => ⟨inv_pos.mpr (hpos i),?_⟩⟩
  rw [inv_inv,he]

end LocalizedBoundary.Spectral
