module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# From one-cycle testing to a terminal velocity

After the characteristic calculation, the input is the local pairing
estimate for a dense class of tests.  We prove the accumulated quadrature bound,
weak convergence and convergence in norm after compact velocity reconstruction.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary

open Filter Set MeasureTheory
open scoped Topology

/-- Integrating instead of sampling the inlet term at the left endpoint
of one cycle costs at most the Lipschitz constant times the squared step. -/
theorem cell_quadrature {S L a b : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hLip : ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S, |g x - g y| ≤ L * |x-y|)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) :
    |(b-a)*g a - ∫ t in a..b, g t| ≤ |L| * (b-a)^2 := by
  have hbound : ‖∫ t in a..b, (g a - g t)‖ ≤ (|L| * (b-a)) * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hab] at ht
    rw [Real.norm_eq_abs]
    refine (hLip a ⟨ha, hab.trans hb⟩ t ⟨ha.trans ht.1.le, ht.2.trans hb⟩).trans ?_
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le)]
    exact mul_le_mul (le_abs_self _) (by linarith [ht.2]) (by linarith [ht.1]) (abs_nonneg _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub intervalIntegrable_const
    (hg.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    abs_of_nonneg (sub_nonneg.mpr hab)] at hbound
  exact hbound.trans_eq (by ring)

/-- A local pairing defect bounded by C times the squared step gives
a terminal pairing defect bounded by (C + |L|) S² / n. -/
theorem pairing_error {S C L : ℝ} (hS : 0 < S) {n : ℕ} (hn : 0 < n)
    (A : ℕ → ℝ) (g : ℝ → ℝ) (hg : Continuous g)
    (hLip : ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S, |g x - g y| ≤ L * |x-y|)
    (h0 : A 0 = 0)
    (hstep : ∀ j < n, |A (j+1) - A j - (S/n)*g (j*(S/n))| ≤ C*(S/n)^2) :
    |A n - ∫ t in (0:ℝ)..S, g t| ≤ (C + |L|)*S^2/n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let d := S / (n : ℝ)
  let a := fun j : ℕ => (j : ℝ) * d
  have hd : 0 < d := div_pos hS hn'
  have hend : a n = S := by unfold a d; field_simp
  have hstart : a 0 = 0 := by simp [a]
  have hlength (j : ℕ) : a (j+1) - a j = d := by
    unfold a
    rw [Nat.cast_add, Nat.cast_one]
    ring
  let D := fun j : ℕ => A (j+1) - A j - ∫ t in a j..a (j+1), g t
  have hsum : ∑ j ∈ Finset.range n, D j = A n - ∫ t in (0:ℝ)..S, g t := by
    dsimp only [D]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub,
      intervalIntegral.sum_integral_adjacent_intervals (a := a) (fun _ _ => hg.intervalIntegrable _ _),
      hstart, hend, h0, sub_zero]
  have hlocal (j : ℕ) (hj : j < n) : |D j| ≤ (C + |L|)*d^2 := by
    have ha : 0 ≤ a j := mul_nonneg (Nat.cast_nonneg j) hd.le
    have hab : a j ≤ a (j+1) := sub_nonneg.mp ((hlength j).symm ▸ hd.le)
    have hb : a (j+1) ≤ S := by
      refine le_trans ?_ hend.le
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hd.le
    have hi := cell_quadrature hg hLip ha hab hb
    rw [hlength] at hi
    have hp : |A (j+1) - A j - d*g (a j)| ≤ C*d^2 := hstep j hj
    calc
      |D j| = |(A (j+1) - A j - d*g (a j)) +
          (d*g (a j) - ∫ t in a j..a (j+1), g t)| := by unfold D; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hp hi).trans_eq (by ring))
  rw [← hsum]
  calc
    _ ≤ ∑ j ∈ Finset.range n, |D j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range n, (C + |L|)*d^2 :=
      Finset.sum_le_sum (fun j hj => hlocal j (Finset.mem_range.mp hj))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      unfold d
      field_simp

/-- Convergence of the terminal pairing against a single transported test. -/
theorem pairing_limit {S C L : ℝ} (hS : 0 < S)
    (A : ℕ → ℕ → ℝ) (g : ℝ → ℝ) (hg : Continuous g)
    (hLip : ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S, |g x - g y| ≤ L * |x-y|)
    (h0 : ∀ᶠ n in atTop, A n 0 = 0)
    (hstep : ∀ᶠ n in atTop, ∀ j < n,
      |A n (j+1) - A n j - (S/n)*g (j*(S/n))| ≤ C*(S/n)^2) :
    Tendsto (fun n => A n n) atTop (𝓝 (∫ t in (0:ℝ)..S, g t)) := by
  have hlim : Tendsto (fun n : ℕ => (C + |L|)*S^2/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [eventually_gt_atTop 0, h0, hstep] with n hn hn0 hnstep
  rw [Real.norm_eq_abs]
  exact pairing_error hS hn (A n) g hg hLip hn0 hnstep

/-- The pairing identities and local characteristic estimate needed for
one test. The functions A and g and both error constants may depend on
the test. Here X n is the terminal pairing and T the desired pairing. -/
def PairingData (S : ℝ) (X : ℕ → ℝ) (T : ℝ) : Prop :=
  ∃ (A : ℕ → ℕ → ℝ) (g : ℝ → ℝ) (C L : ℝ), Continuous g ∧
    (∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S, |g x - g y| ≤ L * |x-y|) ∧
    (∀ᶠ n in atTop, A n 0 = 0) ∧
    (∀ᶠ n in atTop, A n n = X n) ∧
    (∫ t in (0:ℝ)..S, g t) = T ∧
    (∀ᶠ n in atTop, ∀ j < n,
      |A n (j+1) - A n j - (S/n)*g (j*(S/n))| ≤ C*(S/n)^2)

theorem PairingData.tendsto {S : ℝ} {X : ℕ → ℝ} {T : ℝ} (h : PairingData S X T) (hS : 0 < S) :
    Tendsto X atTop (𝓝 T) := by
  obtain ⟨A, g, C, L, hg, hLip, h0, hfinal, hT, hstep⟩ := h
  rw [← hT]
  exact (pairing_limit hS A g hg hLip h0 hstep).congr' hfinal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Weak convergence on a norm-bounded sequence suffices for convergence
in norm after applying the compact velocity operator. -/
theorem compact_reconstruction (K : E →L[ℝ] F) (hK : IsCompactOperator K)
    {w : ℕ → E} {t : E} {M : ℝ} (hb : ∀ n, ‖w n‖ ≤ M)
    (hw : ∀ p : E →L[ℝ] ℝ, Tendsto (fun n => p (w n)) atTop (𝓝 (p t))) :
    Tendsto (fun n => K (w n)) atTop (𝓝 (K t)) := by
  have hK' : IsCompactOperator K.toLinearMap := hK
  obtain ⟨s, hs, hsK⟩ := hK'.image_closedBall_subset_compact M
  apply hs.tendsto_nhds_of_unique_mapClusterPt
  · exact Eventually.of_forall fun n => hsK ⟨w n, by simpa using hb n, rfl⟩
  intro y _ hy
  obtain ⟨u, hu, hlim⟩ := hy.tendsto_subseq
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro p
  exact tendsto_nhds_unique ((p.continuous.tendsto _).comp hlim)
    ((hw (p.comp K)).comp hu.tendsto_atTop)

/-- Extension from test functionals to the full dual. In the scalar L² model
the dense test class is given by pairing with compactly supported smooth functions. -/
theorem dense_test_limit {w : ℕ → E} {t : E} {M : ℝ} (hb : ∀ n, ‖w n‖ ≤ M)
    {D : Set (E →L[ℝ] ℝ)} (hD : Dense D)
    (h : ∀ p ∈ D, Tendsto (fun n => p (w n)) atTop (𝓝 (p t))) (p : E →L[ℝ] ℝ) :
    Tendsto (fun n => p (w n)) atTop (𝓝 (p t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hM := (norm_nonneg _).trans (hb 0)
  have hr : 0 < M + ‖t‖ + 1 := by positivity
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp (hD p)
    (ε / 2 / (M + ‖t‖ + 1)) (by positivity)
  rw [dist_eq_norm, lt_div_iff₀ hr] at hpq
  filter_upwards [Metric.tendsto_nhds.mp (h q hq) (ε/2) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have hbound : ‖w n - t‖ ≤ M + ‖t‖ + 1 :=
    (norm_sub_le _ _).trans (by linarith [hb n])
  have hsmall : |(p - q) (w n - t)| < ε / 2 := by
    rw [← Real.norm_eq_abs]
    exact ((p-q).le_opNorm _).trans_lt
      ((mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_lt hpq)
  calc
    |p (w n) - p t| = |(p - q) (w n - t) + (q (w n) - q t)| := by
      rw [map_sub, sub_apply, sub_apply]
      congr 1
      ring
    _ < ε := (abs_add_le _ _).trans_lt (by linarith)

/-- The cell estimates for a dense class of tests, the uniform
vorticity bound, and compactness of K imply convergence of velocities. -/
theorem velocity_limit (K : E →L[ℝ] F) (hK : IsCompactOperator K)
    {w : ℕ → E} {t : E} {M S : ℝ} (hS : 0 < S) (hb : ∀ n, ‖w n‖ ≤ M)
    {D : Set (E →L[ℝ] ℝ)} (hD : Dense D)
    (hcell : ∀ p ∈ D, PairingData S (fun n => p (w n)) (p t)) :
    Tendsto (fun n => K (w n)) atTop (𝓝 (K t)) :=
  compact_reconstruction K hK hb
    (dense_test_limit hb hD (fun p hp => (hcell p hp).tendsto hS))

end LocalizedBoundary
