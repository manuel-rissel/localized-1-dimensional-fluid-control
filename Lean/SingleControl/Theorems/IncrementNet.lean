module
public import SingleControl.Theorems.IncrementJump

/-! # Approximating a compact family of increments by a single finite list -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Increments
open Set SingleControl.UniformReturn

variable {X R J : Type} [NormedAddCommGroup X] [TopologicalSpace J]
  {T a b c ε : ℝ} {P : Clock X R T} {K : Set X}

variable [NormedSpace ℝ X] [CompactSpace J]

/-- Continuous barycentric coordinates on a finite net. This version also
works in a normed space without an orthogonal projection. -/
theorem finite_net (Z : C(J,X)) (he : 0 < ε) :
    ∃ (s : Finset X) (A : X → C(J,ℝ)), (∀ z ∈ s, z ∈ range Z) ∧
      ∀ j, dist (∑ z ∈ s, A z j • z) (Z j) < ε := by
  classical
  obtain ⟨B,hB,hfin,hcover⟩ :=
    IsCompact.finite_cover_balls (isCompact_range Z.continuous) (half_pos he)
  let s := hfin.toFinset
  let W (z : X) (j : J) := max (ε / 2 - dist (Z j) z) 0
  let D (j : J) := ∑ z ∈ s, W z j
  have hw (z : X) (j : J) : 0 ≤ W z j := le_max_right _ _
  have hc (z : X) : Continuous (W z) :=
    (continuous_const.sub (Z.continuous.dist continuous_const)).max continuous_const
  have hd (j : J) : 0 < D j := by
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hcover (mem_range_self j))
    exact Finset.sum_pos' (fun z _ => hw z j)
      ⟨z,hfin.mem_toFinset.mpr hz,lt_max_of_lt_left (sub_pos.mpr (Metric.mem_ball.mp h))⟩
  have hdc : Continuous D := continuous_finsetSum s fun z _ => hc z
  let A (z : X) : C(J,ℝ) :=
    ⟨fun j => W z j / D j,(hc z).div hdc (fun j => (hd j).ne')⟩
  refine ⟨s,A,fun z hz => hB (hfin.mem_toFinset.mp hz),fun j => ?_⟩
  have ha : ∑ z ∈ s, A z j = 1 := by
    change (∑ z ∈ s, W z j / D j) = 1
    rw [← Finset.sum_div]
    exact div_self (hd j).ne'
  have heq : (∑ z ∈ s, A z j • z) - Z j = ∑ z ∈ s, A z j • (z - Z j) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul,ha,one_smul]
  rw [dist_eq_norm,heq]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans
      (Finset.sum_le_sum (g := fun z => A z j * (ε/2)) ?_)) ?_
  · intro z hz
    have hn : 0 ≤ A z j := div_nonneg (hw z j) (hd j).le
    rw [norm_smul,Real.norm_of_nonneg hn,← dist_eq_norm,dist_comm]
    by_cases h : dist (Z j) z ≤ ε/2
    · exact mul_le_mul_of_nonneg_left h hn
    have hzero : A z j = 0 := by
      change max (ε/2 - dist (Z j) z) 0 / D j = 0
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),zero_div]
    simp [hzero]
  · rw [← Finset.sum_mul,ha,one_mul]
    exact half_lt_self he

end SingleControl.Theorems.Increments
