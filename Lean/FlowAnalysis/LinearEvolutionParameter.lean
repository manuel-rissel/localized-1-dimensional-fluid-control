module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LinearEvolution
public import FlowAnalysis.SmoothParametricIntegral

@[expose] public section

/-!
# Local bounds and actual parameter dependence of the Peano--Baker series

The coefficient need not have a global time bound.  Factorial bounds on
compact time intervals suffice, and joint continuity is proved from uniform
convergence on compact parameter neighborhoods.
-/

open Set MeasureTheory Filter
open scoped Topology Interval Nat

namespace FlowAnalysis.LinearEvolutionParameter

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

open LinearEvolution

theorem abs_le_of_mem_uIcc_zero {s t R : ℝ} (hR : 0 ≤ R) (ht : |t| ≤ R)
    (hs : s ∈ uIcc 0 t) : |s| ≤ R := by
  exact abs_le.mpr (uIcc_subset_Icc ⟨by linarith, hR⟩ (abs_le.mp ht) hs)

omit [CompleteSpace V] in
/-- Only the coefficient on the actual integration interval is used. -/
theorem term_norm_le_on_interval (A : ℝ → V →L[ℝ] V)
    (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hbound : ∀ s, |s| ≤ R → ‖A s‖ ≤ M) (x₀ : V) (n : ℕ)
    (t : ℝ) (ht : |t| ≤ R) :
    ‖term A x₀ n t‖ ≤ (M * |t|) ^ n / n.factorial * ‖x₀‖ := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    calc
      ‖term A x₀ (n + 1) t‖ = ‖∫ s in uIoc (0 : ℝ) t, A s (term A x₀ n s)‖ :=
        intervalIntegral.norm_intervalIntegral_eq _ _ _ _
      _ ≤ ∫ s in uIoc (0 : ℝ) t,
          (M ^ (n + 1) / n.factorial * ‖x₀‖) * |s| ^ n := by
        apply MeasureTheory.norm_integral_le_of_norm_le
          (Continuous.integrableOn_uIoc (by fun_prop))
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        have hsR := abs_le_of_mem_uIcc_zero hR ht (uIoc_subset_uIcc hs)
        calc
          ‖A s (term A x₀ n s)‖ ≤ ‖A s‖ * ‖term A x₀ n s‖ := (A s).le_opNorm _
          _ ≤ M * ((M * |s|) ^ n / n.factorial * ‖x₀‖) :=
            mul_le_mul (hbound s hsR) (ih s hsR) (norm_nonneg _) hM
          _ = _ := by rw [pow_succ]; ring
      _ = (M * |t|) ^ (n + 1) / (n + 1).factorial * ‖x₀‖ := by
        rw [MeasureTheory.integral_const_mul]
        have hp := integral_pow_abs_sub_uIoc (a := (0 : ℝ)) (b := t) (n := n)
        simp only [sub_zero] at hp
        rw [hp, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
        field_simp

/-- Compactness supplies the coefficient bound; summability requires no
global boundedness hypothesis. -/
theorem term_summable_of_continuous (A : ℝ → V →L[ℝ] V)
    (hA : Continuous A) (x₀ : V) (t : ℝ) :
    Summable (fun n => term A x₀ n t) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (-|t|) |t|)).exists_bound_of_continuousOn
    hA.continuousOn
  have hMn : 0 ≤ M := (norm_nonneg (A 0)).trans
    (hM 0 ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩)
  apply Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (M * |t|)).mul_right ‖x₀‖)
  intro n
  exact term_norm_le_on_interval A M |t| hMn (abs_nonneg t)
    (fun s hs => hM s (abs_le.mp hs)) x₀ n t le_rfl

omit [CompleteSpace V] in
/-- Every term is jointly continuous in time, coefficient parameters, and
the parameter-dependent initial state. -/
theorem term_joint_continuous {P : Type*} [TopologicalSpace P]
    (A : ℝ × P → V →L[ℝ] V) (hA : Continuous A)
    (x₀ : P → V) (hx₀ : Continuous x₀) (n : ℕ) :
    Continuous (fun p : ℝ × P => term (fun s => A (s, p.2)) (x₀ p.2) n p.1) := by
  induction n with
  | zero => exact hx₀.comp continuous_snd
  | succ n ih =>
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (s := fun p : ℝ × P => p.1) (a₀ := 0) _ continuous_fst
    exact (hA.comp (continuous_snd.prodMk continuous_fst.snd)).clm_apply
      (ih.comp (continuous_snd.prodMk continuous_fst.snd))

/-- Uniform convergence on a compact cylinder proves joint continuity of
the actual sum.  All constants are manufactured from the input coefficient
and initial data on a compact neighborhood of the observation. -/
theorem solution_joint_continuous {P : Type*} [TopologicalSpace P] [LocallyCompactSpace P]
    (A : ℝ × P → V →L[ℝ] V) (hA : Continuous A)
    (x₀ : P → V) (hx₀ : Continuous x₀) :
    Continuous (fun p : ℝ × P => solution (fun s => A (s, p.2)) (x₀ p.2) p.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds p.2
  let R := |p.1| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hpR : |p.1| < R := by dsimp [R]; linarith
  have hpK : p.2 ∈ K := mem_of_mem_nhds hKn
  obtain ⟨M, hM⟩ := ((isCompact_Icc : IsCompact (Icc (-R) R)).prod hK).exists_bound_of_continuousOn
    hA.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hx₀.continuousOn
  have hMn : 0 ≤ M := (norm_nonneg (A (0, p.2))).trans
    (hM (0, p.2) ⟨⟨by linarith, hR.le⟩, hpK⟩)
  have hBn : 0 ≤ B := (norm_nonneg (x₀ p.2)).trans (hB p.2 hpK)
  let u : ℕ → ℝ := fun n => (M * R) ^ n / n.factorial * B
  have hu : Summable u := (Real.summable_pow_div_factorial (M * R)).mul_right B
  have hsum : ContinuousOn
      (fun q : ℝ × P => solution (fun s => A (s, q.2)) (x₀ q.2) q.1)
      (Icc (-R) R ×ˢ K) := by
    apply continuousOn_tsum (fun n => (term_joint_continuous A hA x₀ hx₀ n).continuousOn) hu
    intro n q hq
    have hqR : |q.1| ≤ R := abs_le.mpr hq.1
    calc
      ‖term (fun s => A (s, q.2)) (x₀ q.2) n q.1‖ ≤
          (M * |q.1|) ^ n / n.factorial * ‖x₀ q.2‖ :=
        term_norm_le_on_interval _ M R hMn hR.le
          (fun s hs => hM (s, q.2) ⟨abs_le.mp hs, hq.2⟩) _ n q.1 hqR
      _ ≤ u n := by
        dsimp [u]
        gcongr
        exact hB q.2 hq.2
  have hn : Icc (-R) R ×ˢ K ∈ 𝓝 p :=
    prod_mem_nhds (Icc_mem_nhds (abs_lt.mp hpR).1 (abs_lt.mp hpR).2) hKn
  exact hsum.continuousAt hn

/-- The actual time evolution is continuous for every continuous coefficient. -/
theorem solution_continuous (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (x₀ : V) :
    Continuous (solution A x₀) := by
  exact (solution_joint_continuous (fun p : ℝ × ℝ => A p.1)
    (hA.comp continuous_fst) (fun _ => x₀) continuous_const).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))))

omit [CompleteSpace V] in
/-- Changing a coefficient away from an interval containing zero does not
change any iterated integral on that interval. -/
theorem term_eq_of_eqOn (A B : ℝ → V →L[ℝ] V) (a b : ℝ)
    (hzero : (0 : ℝ) ∈ Icc a b) (hAB : EqOn A B (Icc a b))
    (x₀ : V) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    term A x₀ n t = term B x₀ n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' := uIcc_subset_Icc hzero ht hs
    change A s (term A x₀ n s) = B s (term B x₀ n s)
    rw [hAB hs', ih s hs']

omit [CompleteSpace V] in
theorem solution_eq_of_eqOn (A B : ℝ → V →L[ℝ] V) (a b : ℝ)
    (hzero : (0 : ℝ) ∈ Icc a b) (hAB : EqOn A B (Icc a b))
    (x₀ : V) (t : ℝ) (ht : t ∈ Icc a b) :
    solution A x₀ t = solution B x₀ t :=
  tsum_congr fun n => term_eq_of_eqOn A B a b hzero hAB x₀ n t ht

/-- The actual series solves the ODE for any continuous coefficient.
Localization to an interval containing zero and the observation discharges
the global bound used in the series construction. -/
theorem solution_hasDerivAt (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (x₀ : V) (t : ℝ) : HasDerivAt (solution A x₀) (A t (solution A x₀ t)) t := by
  let R := |t| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have htR : |t| < R := by dsimp [R]; linarith
  have hab : -R ≤ R := by linarith
  let B := fun s : ℝ => A (projIcc (-R) R hab s)
  have hB : Continuous B := hA.comp (continuous_subtype_val.comp continuous_projIcc)
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn
    hA.continuousOn
  have hMn : 0 ≤ M := (norm_nonneg (A 0)).trans (hM 0 ⟨by linarith, hR.le⟩)
  have hbound : ∀ s, ‖B s‖ ≤ M := fun s => hM _ (projIcc (-R) R hab s).property
  have hAB : EqOn A B (Icc (-R) R) := by
    intro s hs
    simp only [B, projIcc_of_mem hab hs]
  have heq : ∀ s ∈ Icc (-R) R, solution A x₀ s = solution B x₀ s :=
    fun s hs => solution_eq_of_eqOn A B (-R) R ⟨by linarith, hR.le⟩ hAB x₀ s hs
  have hev : solution A x₀ =ᶠ[𝓝 t] solution B x₀ := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp htR).1 (abs_lt.mp htR).2] with s hs
    exact heq s ⟨hs.1.le, hs.2.le⟩
  have ht : t ∈ Icc (-R) R := abs_le.mp htR.le
  have hh := (LinearEvolution.solution_hasDerivAt B hB M hMn hbound x₀ t).congr_of_eventuallyEq
    hev
  rwa [← hAB ht, ← heq t ht] at hh

omit [CompleteSpace V] in
/-- A linear change of the time variable is an identity of the actual
iterated integrals, including negative and zero scale factors. -/
theorem term_time_scale (A : ℝ → V →L[ℝ] V) (x₀ : V) (c : ℝ)
    (n : ℕ) (t : ℝ) :
    term (fun s => c • A (c * s)) x₀ n t = term A x₀ n (c * t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [term, smul_apply, ih]
    rw [intervalIntegral.integral_smul]
    simpa only [mul_zero] using
      intervalIntegral.smul_integral_comp_mul_left
        (fun s => A s (term A x₀ n s)) (a := 0) (b := t) c

omit [CompleteSpace V] in
theorem solution_time_scale (A : ℝ → V →L[ℝ] V) (x₀ : V) (c t : ℝ) :
    solution (fun s => c • A (c * s)) x₀ t = solution A x₀ (c * t) :=
  tsum_congr fun n => term_time_scale A x₀ c n t

end

end FlowAnalysis.LinearEvolutionParameter
