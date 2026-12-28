module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.CompactLadyzhenskaya
public import FlowAnalysis.PeriodizationUnfolding
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-!
# Ladyzhenskaya interpolation on the unit periodic square

A fixed compact smooth cutoff, equal to one on the square, reduces the
periodic estimate to the proved compact planar inequality. Actual lattice
unfolding bounds the cutoff-weighted full-plane integrals by cell integrals.
-/

noncomputable section

namespace FlowAnalysis.PeriodicLadyzhenskaya

open Set MeasureTheory Periodization
open scoped Topology

abbrev Plane := ℝ × ℝ

def cell : Set Plane := Icc (0, 0) (1, 1)

def cutoff : ContDiffBump (0 : Plane) := ⟨2, 3, by norm_num, by norm_num⟩

theorem cutoff_eq_one {x : Plane} (hx : x ∈ cell) : cutoff x = 1 := by
  apply cutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖x‖ ≤ (2 : ℝ)
  rw [Prod.norm_def]
  change max |x.1| |x.2| ≤ 2
  change (0 ≤ x.1 ∧ 0 ≤ x.2) ∧ (x.1 ≤ 1 ∧ x.2 ≤ 1) at hx
  rw [abs_of_nonneg hx.1.1, abs_of_nonneg hx.1.2]
  exact max_le (by linarith [hx.2.1]) (by linarith [hx.2.2])

/-- Locally finite periodization preserves continuity, including for
derivative-norm weights that need not themselves be smooth. -/
theorem continuous_periodize {w : Plane → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) :
    Continuous (periodize 1 w) := by
  exact continuous_finsum (fun n : Lattice =>
    hw.comp (continuous_id.add continuous_const))
      (locallyFinite_translates (by norm_num) hc)

/-- A fixed compact weight costs only a fixed constant when integrated
against a nonnegative continuous periodic multiplier. -/
theorem exists_weight_bound (w : Plane → ℝ)
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : Plane → ℝ), Continuous g →
      (∀ p n, g (p + shift 1 n) = g p) → (∀ p, 0 ≤ g p) →
      (∫ p, g p * w p) ≤ C * ∫ p in cell, g p := by
  have hpw := continuous_periodize hw hc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hpw.continuousOn (s := cell))
  refine ⟨max B 1, le_max_right _ _, ?_⟩
  intro g hg hp hn
  have hgi : IntegrableOn g cell := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hpi : IntegrableOn (fun p => g p * periodize 1 w p) cell :=
    (hg.mul hpw).continuousOn.integrableOn_compact isCompact_Icc
  have heq := PeriodizationUnfolding.integral_periodic_mul_eq_cell g w hg hp hw hc 0 0
  norm_num only [zero_add] at heq
  rw [heq]
  change (∫ p in cell, g p * periodize 1 w p) ≤ _
  calc
    _ ≤ ∫ p in cell, g p * max B 1 := by
      apply setIntegral_mono_on hpi (hgi.mul_const _) measurableSet_Icc
      intro p hpc
      apply mul_le_mul_of_nonneg_left _ (hn p)
      exact (le_abs_self _).trans ((hB p hpc).trans (le_max_left _ _))
    _ = max B 1 * ∫ p in cell, g p := by rw [integral_mul_const, mul_comm]

theorem fderiv_periodic (u : Plane → ℝ)
    (hp : ∀ p n, u (p + shift 1 n) = u p) (p : Plane) (n : Lattice) :
    fderiv ℝ u (p + shift 1 n) = fderiv ℝ u p := by
  rw [← fderiv_comp_add_right]
  congr 1
  funext x
  exact hp x n

/-- The periodic scalar Ladyzhenskaya inequality. The same finite constant
works for every actual periodic `C¹` field. The zeroth-order term accounts
for constants on the torus. -/
theorem exists_scalar_constant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Plane → ℝ), ContDiff ℝ 1 u →
      (∀ p n, u (p + shift 1 n) = u p) →
      (∫ p in cell, (u p) ^ 4) ≤ C * (∫ p in cell, (u p) ^ 2) *
        ((∫ p in cell, (u p) ^ 2) + (∫ p in cell, ‖fderiv ℝ u p‖ ^ 2)) := by
  let χ : Plane → ℝ := cutoff
  have hχ : ContDiff ℝ 1 χ := cutoff.contDiff
  have hcχ : HasCompactSupport χ := cutoff.hasCompactSupport
  have hχd : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by norm_num)
  have hcχd : HasCompactSupport (fderiv ℝ χ) := hcχ.fderiv (𝕜 := ℝ)
  have hw0 : Continuous (fun p => χ p ^ 2) := hχ.continuous.pow 2
  have hcw0 : HasCompactSupport (fun p => χ p ^ 2) :=
    hcχ.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  have hw1 : Continuous (fun p => ‖fderiv ℝ χ p‖ ^ 2) := hχd.norm.pow 2
  have hcw1 : HasCompactSupport (fun p => ‖fderiv ℝ χ p‖ ^ 2) :=
    hcχd.norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  obtain ⟨C0, hC0, hb0⟩ := exists_weight_bound _ hw0 hcw0
  obtain ⟨C1, hC1, hb1⟩ := exists_weight_bound _ hw1 hcw1
  let K : ℝ := (CompactLadyzhenskaya.constant : ℝ) ^ 2 * 2 * C0 * (C0 + C1)
  have hC0n : 0 ≤ C0 := by linarith
  have hC1n : 0 ≤ C1 := by linarith
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro u hu hp
  let v : Plane → ℝ := fun p => χ p * u p
  have hv : ContDiff ℝ 1 v := hχ.mul hu
  have hcv : HasCompactSupport v := hcχ.mul_right
  have hvi2 : Integrable (fun p => v p ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · simpa only [Pi.pow_def] using hv.continuous.pow 2
    · exact hcv.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  have hvi4 : Integrable (fun p => v p ^ 4) := by
    apply Continuous.integrable_of_hasCompactSupport
    · simpa only [Pi.pow_def] using hv.continuous.pow 4
    · exact hcv.comp_left (g := fun x : ℝ => x ^ 4) (by norm_num)
  have hvdi : Integrable (fun p => ‖fderiv ℝ v p‖ ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · simpa only [Pi.pow_def] using (hv.continuous_fderiv (by norm_num)).norm.pow 2
    · exact (hcv.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  have hui : Continuous (fun p => u p ^ 2) := hu.continuous.pow 2
  have hudi : Continuous (fun p => ‖fderiv ℝ u p‖ ^ 2) :=
    (hu.continuous_fderiv (by norm_num)).norm.pow 2
  have hp0 : ∀ p n, (u (p + shift 1 n)) ^ 2 = (u p) ^ 2 := by
    intro p n
    rw [hp]
  have hp1 : ∀ p n, ‖fderiv ℝ u (p + shift 1 n)‖ ^ 2 = ‖fderiv ℝ u p‖ ^ 2 := by
    intro p n
    rw [fderiv_periodic u hp]
  let E : ℝ := ∫ p in cell, u p ^ 2
  let D : ℝ := ∫ p in cell, ‖fderiv ℝ u p‖ ^ 2
  have hE : 0 ≤ E := integral_nonneg (fun p => sq_nonneg _)
  have hD : 0 ≤ D := integral_nonneg (fun p => sq_nonneg _)
  have hL2 : (∫ p, v p ^ 2) ≤ C0 * E := by
    have hb := hb0 (fun p => u p ^ 2) hui hp0 (fun p => sq_nonneg _)
    convert hb using 1
    congr 1
    funext p
    dsimp [v]
    ring
  have hI0 : Integrable (fun p => ‖fderiv ℝ u p‖ ^ 2 * χ p ^ 2) :=
    (hudi.mul hw0).integrable_of_hasCompactSupport hcw0.mul_left
  have hI1 : Integrable (fun p => u p ^ 2 * ‖fderiv ℝ χ p‖ ^ 2) :=
    (hui.mul hw1).integrable_of_hasCompactSupport hcw1.mul_left
  have hdpoint (p : Plane) : ‖fderiv ℝ v p‖ ^ 2 ≤
      2 * (‖fderiv ℝ u p‖ ^ 2 * χ p ^ 2 + u p ^ 2 * ‖fderiv ℝ χ p‖ ^ 2) := by
    have hn : ‖fderiv ℝ v p‖ ≤
        |χ p| * ‖fderiv ℝ u p‖ + |u p| * ‖fderiv ℝ χ p‖ := by
      dsimp [v]
      rw [fderiv_fun_mul (hχ.differentiable (by norm_num) p) (hu.differentiable (by norm_num) p)]
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le
        (χ p • fderiv ℝ u p) (u p • fderiv ℝ χ p)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hcross := sq_nonneg (|χ p| * ‖fderiv ℝ u p‖ - |u p| * ‖fderiv ℝ χ p‖)
    nlinarith [sq_abs (χ p), sq_abs (u p)]
  have hgrad : (∫ p, ‖fderiv ℝ v p‖ ^ 2) ≤ 2 * (C0 + C1) * (E + D) := by
    have hm := integral_mono hvdi ((hI0.add hI1).const_mul 2) hdpoint
    rw [integral_const_mul] at hm
    simp only [Pi.add_apply] at hm
    rw [integral_add hI0 hI1] at hm
    have hbD := hb0 (fun p => ‖fderiv ℝ u p‖ ^ 2) hudi hp1 (fun p => sq_nonneg _)
    have hbE := hb1 (fun p => u p ^ 2) hui hp0 (fun p => sq_nonneg _)
    change _ ≤ C0 * D at hbD
    change _ ≤ C1 * E at hbE
    nlinarith [mul_nonneg hC0n hE, mul_nonneg hC1n hD]
  have hcell : (∫ p in cell, u p ^ 4) ≤ ∫ p, v p ^ 4 := by
    calc
      _ = ∫ p in cell, v p ^ 4 := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro p hpc
        simp [v, χ, cutoff_eq_one hpc]
      _ ≤ _ := setIntegral_le_integral hvi4 (ae_of_all _ (fun p => by positivity))
  have hlady := CompactLadyzhenskaya.scalar_integral v hv hcv
  calc
    (∫ p in cell, u p ^ 4) ≤ _ := hcell.trans hlady
    _ ≤ (CompactLadyzhenskaya.constant : ℝ) ^ 2 * (C0 * E) *
        (2 * (C0 + C1) * (E + D)) := by
      gcongr
    _ = K * E * (E + D) := by dsimp [K]; ring

end FlowAnalysis.PeriodicLadyzhenskaya
