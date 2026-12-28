module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Accumulation of discrete errors

The discrete Grönwall estimate propagates a scalar recurrence on a
finite mesh. The local defect and short-time Lipschitz bounds enter
as hypotheses of the recurrence.
-/

namespace FlowAnalysis.Timestepping

/-- A finite discrete Grönwall bound. There is no hypothesis concerning
recurrence steps beyond the chosen terminal index. -/
theorem discrete_error_bound (e : ℕ → ℝ) (a b : ℝ) (ha : 1 ≤ a)
    (hb : 0 ≤ b) (hzero : e 0 ≤ 0) (n : ℕ) :
    (∀ k < n, e (k + 1) ≤ a * e k + b) →
      e n ≤ (n : ℝ) * b * a ^ n := by
  induction n with
  | zero =>
    intro _
    simpa using hzero
  | succ n ih =>
    intro hstep
    have hn := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have ha₀ : 0 ≤ a := by linarith
    have hpow : (1 : ℝ) ≤ a ^ (n + 1) := one_le_pow₀ ha
    have hbpow : b ≤ b * a ^ (n + 1) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hb
    calc
      e (n + 1) ≤ a * e n + b := hstep n (Nat.lt_succ_self n)
      _ ≤ a * ((n : ℝ) * b * a ^ n) + b := by
        exact add_le_add_left (mul_le_mul_of_nonneg_left hn ha₀) b
      _ ≤ a * ((n : ℝ) * b * a ^ n) + b * a ^ (n + 1) := by
        exact add_le_add_right hbpow _
      _ = ((n + 1 : ℕ) : ℝ) * b * a ^ (n + 1) := by
        simp only [Nat.cast_add, Nat.cast_one, pow_succ]
        ring

/-- A mesh with local defect `C Δ²` and stability `exp(C Δ)` has global
endpoint error bounded by `C L² exp(C L) / n`. -/
theorem splitting_error_bound (e : ℕ → ℝ) (C L : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hzero : e 0 ≤ 0)
    (n : ℕ) (hn : 0 < n)
    (hstep : ∀ k < n, e (k + 1) ≤
      Real.exp (C * (L / (n : ℝ))) * e k + C * (L / (n : ℝ)) ^ 2) :
    e n ≤ (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) := by
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have ha : 1 ≤ Real.exp (C * (L / (n : ℝ))) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have he := discrete_error_bound e (Real.exp (C * (L / (n : ℝ))))
    (C * (L / (n : ℝ)) ^ 2) ha (by positivity) hzero n hstep
  have hexp : Real.exp (C * (L / (n : ℝ))) ^ n = Real.exp (C * L) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  calc
    e n ≤ (n : ℝ) * (C * (L / (n : ℝ)) ^ 2) *
      Real.exp (C * (L / (n : ℝ))) ^ n := he
    _ = (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) := by
      rw [hexp]
      field_simp

/-- The bound can be made smaller than every positive error tolerance by a
finite mesh choice. This is a genuine Archimedean argument, not a formal limit
notation without an existence proof. -/
theorem exists_finite_mesh (K : ℝ) (hK : 0 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → K / (n : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (K / ε + 1)
  have hNpos : 0 < N := by
    have : 0 < (N : ℝ) := by
      have hkdiv : 0 ≤ K / ε := div_nonneg hK hε.le
      linarith
    exact_mod_cast this
  refine ⟨N, hNpos, ?_⟩
  intro n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hNpos hn)
  apply (div_lt_iff₀ hnpos).mpr
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hdiv : K / ε < (n : ℝ) := by linarith
  have := (div_lt_iff₀ hε).mp hdiv
  nlinarith

end FlowAnalysis.Timestepping
