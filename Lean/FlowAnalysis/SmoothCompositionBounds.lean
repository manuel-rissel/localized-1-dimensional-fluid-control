module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Finite-order bounds for a smooth weighted pullback

On a fixed compact set, multiplication by a fixed smooth operator-valued
coefficient followed by a fixed smooth change of variables is bounded in every
finite derivative order.  The constant depends on the fixed maps and the
compact set, but not on the function being pulled back.  The proof uses actual
iterated Fréchet derivatives, the quantitative chain rule and Leibniz bound.

These are bounds for finite-order uniform derivatives.  They do not assert
Sobolev pullback estimates or a change-of-variables formula for volume.
-/

open Set

namespace FlowAnalysis.SmoothCompositionBounds

noncomputable section

variable {D E V W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Every derivative through a fixed order has one common bound on a compact
set; the bound is chosen at least one to control powers in the chain rule. -/
theorem exists_uniform_derivative_bound (f : D → V)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (K : Set D) (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  induction n with
  | zero =>
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
      refine ⟨max 1 M, le_max_left _ _, ?_⟩
      intro j hj x hx
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      rw [norm_iteratedFDeriv_zero]
      exact (hM x hx).trans (le_max_right 1 M)
  | succ n ih =>
      obtain ⟨C, hC, hCb⟩ := ih
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
        ((contDiff_infty.mp hf (n + 1)).continuous_iteratedFDeriv le_rfl).continuousOn
      refine ⟨max C M, hC.trans (le_max_left _ _), ?_⟩
      intro j hj x hx
      rcases Nat.eq_or_lt_of_le hj with he | he
      · subst j
        exact (hM x hx).trans (le_max_right _ _)
      · exact (hCb j (Nat.le_of_lt_succ he) x hx).trans (le_max_left _ _)

/-- A fixed smooth weighted pullback has a finite-order uniform derivative
bound linear in the corresponding endpoint derivative bound.  The endpoint
function is differentiated only through the requested order `n`. -/
theorem exists_weighted_pullback_bound (A : D → V →L[ℝ] W) (Φ : D → E)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (K : Set D) (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E → V), ContDiff ℝ (⊤ : ℕ∞) v →
      ∀ M : ℝ, 0 ≤ M →
      (∀ j ≤ n, ∀ x ∈ Φ '' K, ‖iteratedFDeriv ℝ j v x‖ ≤ M) →
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun p => A p (v (Φ p))) x‖ ≤ C * M := by
  obtain ⟨B, hB, hAb⟩ := exists_uniform_derivative_bound A hA K hK n
  obtain ⟨L, hL, hΦb⟩ := exists_uniform_derivative_bound Φ hΦ K hK n
  let C : ℝ := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * B * ((n - i).factorial : ℝ) * L ^ (n - i)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  refine ⟨C, Finset.sum_nonneg (fun i hi => by positivity), ?_⟩
  intro v hv M hM hvb x hx
  have hcomp (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDeriv ℝ k (v ∘ Φ) x‖ ≤ (k.factorial : ℝ) * M * L ^ k := by
    apply norm_iteratedFDeriv_comp_le (contDiff_infty.mp hv k)
      (contDiff_infty.mp hΦ k) le_rfl x
    · intro j hj
      exact hvb j (hj.trans hk) (Φ x) (mem_image_of_mem Φ hx)
    · intro j hj hjk
      exact (hΦb j (hjk.trans hk) x hx).trans
        (by simpa only [pow_one] using (pow_le_pow_right₀ hL hj))
  calc
    ‖iteratedFDeriv ℝ n (fun p => A p (v (Φ p))) x‖ ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i A x‖ * ‖iteratedFDeriv ℝ (n - i) (v ∘ Φ) x‖ :=
      norm_iteratedFDeriv_clm_apply (contDiff_infty.mp hA n)
        (contDiff_infty.mp (hv.comp hΦ) n) x le_rfl
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B *
        (((n - i).factorial : ℝ) * M * L ^ (n - i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      gcongr
      · exact hAb i hi' x hx
      · exact hcomp (n - i) (Nat.sub_le _ _)
    _ = C * M := by
      simp only [C, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

end

end FlowAnalysis.SmoothCompositionBounds
