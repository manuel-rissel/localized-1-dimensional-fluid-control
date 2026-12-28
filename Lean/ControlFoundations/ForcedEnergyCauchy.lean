module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedEnergyEstimate

@[expose] public section

/-!
# Completion estimates for smooth forced approximations

A single reference in a Cauchy tail supplies a uniform H¹ energy
bound for the remaining approximations. The estimate with varying
comparison reference then gives convergence in both energy norms.
-/

noncomputable section

namespace ControlFoundations.ForcedEnergyEstimate

open FlowAnalysis Set MeasureTheory RealSmoothSobolev TorusSobolev
open PhysicalForcedReference

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {ν T : ℝ}

private def cost (v : Reference ν T) : ℝ :=
  ∫ s in Icc (0 : ℝ) T, ‖realize 1 (v.state s)‖ ^ 2

private def factor (v : Reference ν T) : ℝ :=
  Real.exp ((1 + 2 * ν) * T + rate ν * cost v)

private def h1Gap (u v : Reference ν T) : ℝ :=
  ∫ s in Icc (0 : ℝ) T, ‖realize 1 (u.state s) - realize 1 (v.state s)‖ ^ 2

private def dataGap (u v : Reference ν T) : ℝ :=
  ‖(realize 0 (u.state 0)).val - (realize 0 (v.state 0)).val‖ ^ 2 +
    ∫ s in Icc (0 : ℝ) T,
      ‖(realize 0 (field u.force s)).val - (realize 0 (field v.force s)).val‖ ^ 2

private theorem dataGap_nonneg (u v : Reference ν T) : 0 ≤ dataGap u v :=
  add_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _))

private theorem cost_le (u v : Reference ν T) : cost u ≤ 2 * (h1Gap u v + cost v) := by
  have hi (w : Reference ν T) :
      IntegrableOn (fun s => ‖realize 1 (w.state s)‖ ^ 2) (Icc 0 T) :=
    ((w.state_continuousOn 1).norm.pow 2).integrableOn_compact isCompact_Icc
  have hd : IntegrableOn (fun s => ‖realize 1 (u.state s) - realize 1 (v.state s)‖ ^ 2)
      (Icc 0 T) :=
    (((u.state_continuousOn 1).sub (v.state_continuousOn 1)).norm.pow 2).integrableOn_compact
      isCompact_Icc
  unfold cost h1Gap
  rw [← integral_add hd (hi v), ← integral_const_mul]
  apply integral_mono (hi u) ((hd.add (hi v)).const_mul _)
  intro s
  let a := realize 1 (u.state s)
  let b := realize 1 (v.state s)
  change ‖a‖ ^ 2 ≤ 2 * (‖a - b‖ ^ 2 + ‖b‖ ^ 2)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add a b) 2
  nlinarith only [h, sq_nonneg (‖a - b‖ - ‖b‖)]

private theorem comparison (hν : 0 < ν) (u v : Reference ν T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(realize 0 (u.state t)).val - (realize 0 (v.state t)).val‖ ^ 2 ≤ factor v * dataGap u v ∧
      ν / 3 * h1Gap u v ≤ factor v * dataGap u v := by
  have hT := ht.1.trans ht.2
  have h := reference_estimate hν u v ht
  have h' := reference_estimate hν u v (t := T) ⟨hT, le_rfl⟩
  simp only [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at h h'
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)))).trans h,
    (le_add_of_nonneg_left (sq_nonneg _)).trans h'⟩

private theorem factor_bounded (hν : 0 < ν) (hT : 0 < T) (v : ℕ → Reference ν T)
    (hdata : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, dataGap (v n) (v k) < ε) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ n ≥ N, factor (v n) ≤ B := by
  obtain ⟨N, hN⟩ := hdata 1 zero_lt_one
  let M := 2 * (factor (v N) / (ν / 3) + cost (v N))
  refine ⟨Real.exp ((1 + 2 * ν) * T + rate ν * M), Real.exp_pos _, N, ?_⟩
  intro n hn
  have h := (comparison hν (v n) (v N) (t := T) ⟨hT.le, le_rfl⟩).2
  have hB : h1Gap (v n) (v N) ≤ factor (v N) / (ν / 3) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h.trans (mul_le_of_le_one_right (Real.exp_pos _).le (hN n hn N le_rfl).le)
  apply Real.exp_le_exp.mpr
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (rate_nonneg hν))
  exact (cost_le (v n) (v N)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hB le_rfl) (by norm_num))

/-- Cauchy data and forces yield uniform-in-time L² convergence and
L²-in-time H¹ convergence estimates for the same physical solutions. -/
theorem reference_cauchy (hν : 0 < ν) (hT : 0 < T) (v : ℕ → Reference ν T)
    (hx : CauchySeq (fun n => (realize 0 ((v n).state 0)).val))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc (0 : ℝ) T, ‖(realize 0 (field (v n).force s)).val -
        (realize 0 (field (v k).force s)).val‖ ^ 2) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
      ‖(realize 0 ((v n).state t)).val - (realize 0 ((v k).state t)).val‖ < ε ∧
      (∫ s in Icc (0 : ℝ) T, ‖realize 1 ((v n).state s) -
        realize 1 ((v k).state s)‖ ^ 2) < ε := by
  have hdata : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, dataGap (v n) (v k) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx _ (Real.sqrt_pos_of_pos (half_pos hε))
    obtain ⟨K, hK⟩ := hf _ (half_pos hε)
    refine ⟨max N K, ?_⟩
    intro n hn k hk
    have h := hN n ((le_max_left _ _).trans hn) k ((le_max_left _ _).trans hk)
    rw [dist_eq_norm] at h
    have hs := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h
    rw [Real.sq_sqrt (half_pos hε).le] at hs
    exact (add_lt_add hs (hK n ((le_max_right _ _).trans hn) k
      ((le_max_right _ _).trans hk))).trans_eq (add_halves ε)
  obtain ⟨B, hB, N, hN⟩ := factor_bounded hν hT v hdata
  intro ε hε
  let δ := min (ε ^ 2) (ν / 3 * ε)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K, hK⟩ := hdata (δ / B) (div_pos hδ hB)
  refine ⟨max N K, ?_⟩
  intro n hn k hk t ht
  have h := hK n ((le_max_right _ _).trans hn) k ((le_max_right _ _).trans hk)
  have hsmall : factor (v k) * dataGap (v n) (v k) < δ := by
    apply (mul_le_mul_of_nonneg_right (hN k ((le_max_left _ _).trans hk))
      (dataGap_nonneg _ _)).trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp h
  obtain ⟨h₀, h₁⟩ := comparison hν (v n) (v k) ht
  exact ⟨(sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((h₀.trans_lt hsmall).trans_le (min_le_left _ _)),
    lt_of_mul_lt_mul_left ((h₁.trans_lt hsmall).trans_le (min_le_right _ _)) (by positivity)⟩

end ControlFoundations.ForcedEnergyEstimate
