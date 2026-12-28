module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# An actual linear evolution from iterated integrals

The Peano--Baker series is constructed from a continuous operator coefficient.
A global norm bound gives factorial estimates, convergence, and legitimate
termwise differentiation. Existence of a solution is a conclusion, not an input.
-/

open Set MeasureTheory Filter
open scoped Topology Interval Nat

namespace FlowAnalysis.LinearEvolution

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The actual iterated Volterra integrals, including the initial value. -/
def term (A : ℝ → E →L[ℝ] E) (x₀ : E) : ℕ → ℝ → E
  | 0, _ => x₀
  | n + 1, t => ∫ s in (0 : ℝ)..t, A s (term A x₀ n s)

omit [CompleteSpace E] in
@[simp] theorem term_zero (A : ℝ → E →L[ℝ] E) (x₀ : E) (t : ℝ) :
    term A x₀ 0 t = x₀ := rfl

omit [CompleteSpace E] in
@[simp] theorem term_succ_initial (A : ℝ → E →L[ℝ] E) (x₀ : E) (n : ℕ) :
    term A x₀ (n + 1) 0 = 0 := by simp [term]

theorem term_continuous (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (x₀ : E) (n : ℕ) :
    Continuous (term A x₀ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun s => A s (term A x₀ n s)) := hA.clm_apply ih
    exact continuous_iff_continuousAt.mpr fun t =>
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

theorem term_succ_hasDerivAt (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (x₀ : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (term A x₀ (n + 1)) (A t (term A x₀ n t)) t := by
  have hc := hA.clm_apply (term_continuous A hA x₀ n)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

omit [CompleteSpace E] in
/-- The factorial estimate works on both sides of the initial time. -/
theorem term_norm_le (A : ℝ → E →L[ℝ] E)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (x₀ : E) (n : ℕ) (t : ℝ) :
    ‖term A x₀ n t‖ ≤ (M * |t|) ^ n / n.factorial * ‖x₀‖ := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    calc
      ‖term A x₀ (n + 1) t‖ = ‖∫ s in uIoc (0 : ℝ) t, A s (term A x₀ n s)‖ := by
        exact intervalIntegral.norm_intervalIntegral_eq _ _ _ _
      _ ≤ ∫ s in uIoc (0 : ℝ) t,
          (M ^ (n + 1) / n.factorial * ‖x₀‖) * |s| ^ n := by
        apply MeasureTheory.norm_integral_le_of_norm_le
          (Continuous.integrableOn_uIoc (by fun_prop))
        apply Filter.Eventually.of_forall
        intro s
        calc
          ‖A s (term A x₀ n s)‖ ≤ ‖A s‖ * ‖term A x₀ n s‖ := (A s).le_opNorm _
          _ ≤ M * ((M * |s|) ^ n / n.factorial * ‖x₀‖) :=
            mul_le_mul (hbound s) (ih s) (norm_nonneg _) hM
          _ = _ := by rw [pow_succ]; ring
      _ = (M * |t|) ^ (n + 1) / (n + 1).factorial * ‖x₀‖ := by
        rw [MeasureTheory.integral_const_mul]
        have hp := integral_pow_abs_sub_uIoc (a := (0 : ℝ)) (b := t) (n := n)
        simp only [sub_zero] at hp
        rw [hp, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
        field_simp

/-- The genuine convergent Peano--Baker series. -/
def solution (A : ℝ → E →L[ℝ] E) (x₀ : E) (t : ℝ) : E := ∑' n, term A x₀ n t

theorem term_summable (A : ℝ → E →L[ℝ] E)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (x₀ : E) (t : ℝ) :
    Summable (fun n => term A x₀ n t) := by
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (M * |t|)).mul_right ‖x₀‖)
  exact fun n => term_norm_le A M hM hbound x₀ n t

omit [CompleteSpace E] in
@[simp] theorem solution_initial (A : ℝ → E →L[ℝ] E) (x₀ : E) :
    solution A x₀ 0 = x₀ := by
  unfold solution
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => simp


/-- Actual termwise differentiation on a bounded open neighborhood gives
existence of the global linear ODE solution. -/
theorem solution_hasDerivAt (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (x₀ : E) (t : ℝ) :
    HasDerivAt (solution A x₀) (A t (solution A x₀ t)) t := by
  let R := |t| + 1
  let u : ℕ → ℝ := fun n => M * ((M * R) ^ n / n.factorial * ‖x₀‖)
  have hR : 0 < R := by dsimp [R]; positivity
  have hu : Summable u :=
    ((Real.summable_pow_div_factorial (M * R)).mul_right ‖x₀‖).mul_left M
  have hd : ∀ n s, s ∈ Ioo (-R) R → ‖A s (term A x₀ n s)‖ ≤ u n := by
    intro n s hs
    have habs : |s| ≤ R := (abs_le.mpr ⟨hs.1.le, hs.2.le⟩)
    calc
      ‖A s (term A x₀ n s)‖ ≤ ‖A s‖ * ‖term A x₀ n s‖ := (A s).le_opNorm _
      _ ≤ M * ((M * |s|) ^ n / n.factorial * ‖x₀‖) :=
        mul_le_mul (hbound s) (term_norm_le A M hM hbound x₀ n s) (norm_nonneg _) hM
      _ ≤ u n := by
        dsimp [u]
        gcongr
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have ht : t ∈ Ioo (-R) R := by
    dsimp [R]
    constructor
    · have := neg_abs_le t
      linarith
    · have := le_abs_self t
      linarith
  have hsum0 : Summable (fun n => term A x₀ (n + 1) 0) := by
    simpa only [term_succ_initial] using (summable_zero : Summable (fun _ : ℕ => (0 : E)))
  have hdseries := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (-R) R).isPreconnected
    (fun n s _ => term_succ_hasDerivAt A hA x₀ n s) hd h0 hsum0 ht
  have hsum : solution A x₀ = fun s => x₀ + ∑' n, term A x₀ (n + 1) s := by
    funext s
    exact (term_summable A M hM hbound x₀ s).tsum_eq_zero_add
  have hmap : (∑' n, A t (term A x₀ n t)) = A t (solution A x₀ t) :=
    ((A t).map_tsum (term_summable A M hM hbound x₀ t)).symm
  have hh := (hasDerivAt_const t x₀).add hdseries
  change HasDerivAt (fun s => x₀ + ∑' n, term A x₀ (n + 1) s)
    (0 + ∑' n, A t (term A x₀ n t)) t at hh
  rw [← hsum] at hh
  simpa only [zero_add, hmap] using hh

theorem solution_continuous (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (x₀ : E) :
    Continuous (solution A x₀) :=
  continuous_iff_continuousAt.mpr fun t =>
    (solution_hasDerivAt A hA M hM hbound x₀ t).continuousAt


omit [CompleteSpace E] in
/-- Bounded linear coefficients have unique global solutions. -/
theorem solution_unique (A : ℝ → E →L[ℝ] E)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M)
    (f g : ℝ → E) (hf : ∀ t, HasDerivAt f (A t (f t)) t)
    (hg : ∀ t, HasDerivAt g (A t (g t)) t) (heq : f 0 = g 0) : f = g := by
  apply ODE_solution_unique_univ (K := ⟨M, hM⟩) (s := fun _ => Set.univ)
    (v := fun t x => A t x)
  · intro t
    apply ((A t).lipschitzWith.weaken ?_).lipschitzOnWith
    exact_mod_cast hbound t
  · exact fun t => ⟨hf t, mem_univ _⟩
  · exact fun t => ⟨hg t, mem_univ _⟩
  · exact heq


/-- Smooth coefficients give an actually smooth solution in time. This is
bootstrapped from the proved ODE, rather than assumed of a selected solution. -/
theorem solution_contDiff (A : ℝ → E →L[ℝ] E)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (x₀ : E) :
    ContDiff ℝ (⊤ : ℕ∞) (solution A x₀) := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr (solution_continuous A hA.continuous M hM hbound x₀)
  | succ n ih =>
    have hdiff : Differentiable ℝ (solution A x₀) := fun t =>
      (solution_hasDerivAt A hA.continuous M hM hbound x₀ t).differentiableAt
    have heq : deriv (solution A x₀) = fun t => A t (solution A x₀ t) :=
      funext fun t => (solution_hasDerivAt A hA.continuous M hM hbound x₀ t).deriv
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨hdiff, by simp, ?_⟩
    rw [heq]
    exact (contDiff_infty.mp hA n).clm_apply ih


omit [CompleteSpace E] in
/-- The series construction gives the global exponential bound directly. -/
theorem solution_norm_le (A : ℝ → E →L[ℝ] E)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (x₀ : E) (t : ℝ) :
    ‖solution A x₀ t‖ ≤ Real.exp (M * |t|) * ‖x₀‖ := by
  have hs : HasSum (fun n : ℕ => (M * |t|) ^ n / n.factorial) (Real.exp (M * |t|)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  exact tsum_of_norm_bounded (hs.mul_right ‖x₀‖) (term_norm_le A M hM hbound x₀ · t)

end
end FlowAnalysis.LinearEvolution
