module

public import Planar.SmoothReturn.CompactIntegral

/-! # Uniform spatial derivative bounds on compact families -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {E F V G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set V} {f : E × V → F}

variable {n j : ℕ} {x : E} {A B C : ℝ} {g h : E → F} {L : Set E}

/-- Bounds at one point for all spatial orders through `n`. -/
def Through (n : ℕ) (g : E → F) (x : E) (A : ℝ) : Prop :=
  ∀ j ≤ n, ‖iteratedFDeriv ℝ j g x‖ ≤ A

theorem Through.value (h : Through n g x A) : ‖g x‖ ≤ A := by
  simpa only [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le n)

theorem Through.nonneg (h : Through n g x A) : 0 ≤ A := (norm_nonneg _).trans h.value

theorem Through.mono (h : Through n g x A) (hle : A ≤ B) : Through n g x B :=
  fun _ hj => (h _ hj).trans hle

theorem Through.off (hm : x ∉ tsupport g) (ha : 0 ≤ A) : Through n g x A := by
  intro j _
  rw [image_eq_zero_of_notMem_tsupport (fun h => hm (tsupport_iteratedFDeriv_subset j h)),
    norm_zero]
  exact ha

theorem Through.sub (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (ha : Through n g x A) (hb : Through n h x B) : Through n (g-h) x (A+B) := by
  intro j hj
  rw [iteratedFDeriv_sub (hg.of_le (by simp)) (hh.of_le (by simp)),Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add (ha _ hj) (hb _ hj))

theorem Through.map (L : F →L[ℝ] G) (hg : ContDiff ℝ ∞ g)
    (ha : Through n g x A) : Through n (L ∘ g) x (‖L‖ * A) :=
  fun j hj => (L.norm_iteratedFDeriv_comp_left hg.contDiffAt (by simp : (j : ℕ∞ω) ≤ ∞)).trans
    (mul_le_mul_of_nonneg_left (ha _ hj) (norm_nonneg _))

theorem Through.comp {q : F → G} (hq : ContDiff ℝ ∞ q) (hg : ContDiff ℝ ∞ g)
    (ha : Through n q (g x) A) (hb : Through n g x B) (hB : 1 ≤ B) :
    Through n (q ∘ g) x ((n.factorial : ℝ) * B^n * A) := by
  intro j hj
  have hA := ha.nonneg
  have hpos := zero_le_one.trans hB
  refine (norm_iteratedFDeriv_comp_le hq hg (by simp : (j : ℕ∞ω) ≤ ∞) x
    (fun i hi => ha i (hi.trans hj))
    (fun i hi hi' => (hb i (hi'.trans hj)).trans
      (le_self_pow₀ hB (Nat.ne_of_gt hi)))).trans ?_
  rw [mul_right_comm]
  gcongr

theorem section_uniform (h : ContDiff ℝ ∞ f) (hl : IsCompact L) (hk : IsCompact K) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ L, ∀ t ∈ K, Through n (fun y => f (y,t)) x A := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have aux (j : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ L, ∀ t ∈ K,
      ‖iteratedFDeriv ℝ j (fun y => f (y,t)) x‖ ≤ A := by
    obtain ⟨A,hA⟩ := hl.exists_bound_of_continuousOn
      ((section_smooth K h).continuous_iteratedFDeriv (by simp : (j : ℕ∞ω) ≤ ∞)).continuousOn
    refine ⟨max 1 A,le_max_left _ _,?_⟩
    intro x hx t ht
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [← section_iterated h x j v (⟨t,ht⟩ : K)]
    exact ((iteratedFDeriv ℝ j (sectionMap K h.continuous) x v).norm_coe_le_norm _).trans
      (((iteratedFDeriv ℝ j (sectionMap K h.continuous) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((hA _ hx).trans (le_max_right _ _)) (by positivity)))
  induction n with
  | zero =>
    obtain ⟨A,hA,hh⟩ := aux 0
    refine ⟨A,hA,fun x hx t ht j hj => ?_⟩
    exact Nat.eq_zero_of_le_zero hj ▸ hh x hx t ht
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,_,hb⟩ := aux (n+1)
    refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
    intro x hx t ht j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|hj
    · exact (hb _ hx _ ht).trans (le_max_right _ _)
    · exact (ha _ hx _ ht _ (Nat.le_of_lt_succ hj)).trans (le_max_left _ _)

theorem Through.apply {l : E → F →L[ℝ] G} (hl : ContDiff ℝ ∞ l) (hg : ContDiff ℝ ∞ g)
    (ha : Through n l x A) (hb : Through n g x B) :
    Through n (fun y => l y (g y)) x (2^n*A*B) := by
  intro j hj
  have hA := ha.nonneg
  have hB := hb.nonneg
  refine (norm_iteratedFDeriv_clm_apply hl hg x (by simp : (j : ℕ∞ω) ≤ ∞)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A * B := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ha _ (hi'.trans hj)) (by positivity))
        (hb _ ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^j*A*B := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by gcongr; norm_num

theorem Through.fixed {l : E → F →L[ℝ] G} (hl : ContDiff ℝ ∞ l) (ha : Through n l x A)
    (v : F) : Through n (fun y => l y v) x (‖v‖ * A) := by
  intro j hj
  exact (norm_iteratedFDeriv_clm_apply_const (c := v) hl.contDiffAt (by simp :
    (j : ℕ∞ω) ≤ ∞)).trans (mul_le_mul_of_nonneg_left (ha _ hj) (norm_nonneg _))

theorem compact_uniform (h : ContDiff ℝ ∞ g) (hl : IsCompact L) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ L, Through n g x A := by
  obtain ⟨A,hA,he⟩ := section_uniform (h.comp contDiff_fst) hl
    (isCompact_singleton (x := (0:ℝ))) n
  exact ⟨A,hA,fun x hx => he x hx 0 (mem_singleton _)⟩

end Planar.Interior.SmoothReturn
