module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothCompositionBounds
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Pointwise jet bounds and square-integral bounds for weighted pullbacks

The coefficient and transport map are fixed before the endpoint field.  At
each point, the chain and Leibniz rules bound the output derivative by a sum
of endpoint derivatives at the transported point.  Unlike a uniform C^n
estimate, this form can be integrated without replacing endpoint derivatives
by their suprema.  A genuine measure-preserving map then gives a same-order
square-integral estimate. Measure preservation is an explicit geometric
hypothesis of these pullback estimates.
-/

open Set MeasureTheory

noncomputable section

namespace FlowAnalysis.DifferentiatedPullback

variable {D E V W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def jetNormSum (n : ℕ) (v : E → V) (x : E) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ j v x‖

def jetSquareSum (n : ℕ) (v : E → V) (x : E) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ j v x‖ ^ 2

theorem jetNormSum_nonneg (n : ℕ) (v : E → V) (x : E) :
    0 ≤ jetNormSum n v x :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem jetSquareSum_nonneg (n : ℕ) (v : E → V) (x : E) :
    0 ≤ jetSquareSum n v x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem norm_iteratedFDeriv_le_jetNormSum (n : ℕ) (v : E → V)
    (x : E) {j : ℕ} (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j v x‖ ≤ jetNormSum n v x := by
  unfold jetNormSum
  exact Finset.single_le_sum (fun i _ => norm_nonneg (iteratedFDeriv ℝ i v x))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem jetNormSum_sq_le (n : ℕ) (v : E → V) (x : E) :
    jetNormSum n v x ^ 2 ≤ (n + 1 : ℝ) * jetSquareSum n v x := by
  simpa only [jetNormSum, jetSquareSum, Finset.card_range, Nat.cast_add, Nat.cast_one]
    using (sq_sum_le_card_mul_sum_sq
      (s := Finset.range (n + 1)) (f := fun j => ‖iteratedFDeriv ℝ j v x‖))

/-- The endpoint field is evaluated only at the transported point.  The
constant depends on the fixed coefficient, fixed map, compact set and order,
and is chosen before the endpoint field. -/
theorem exists_pointwise_jet_bound (A : D → V →L[ℝ] W) (Φ : D → E)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (K : Set D) (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E → V), ContDiff ℝ (⊤ : ℕ∞) v →
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun p => A p (v (Φ p))) x‖ ≤
        C * jetNormSum n v (Φ x) := by
  obtain ⟨B, hB, hAb⟩ :=
    SmoothCompositionBounds.exists_uniform_derivative_bound A hA K hK n
  obtain ⟨L, hL, hΦb⟩ :=
    SmoothCompositionBounds.exists_uniform_derivative_bound Φ hΦ K hK n
  let C : ℝ := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * B * ((n - i).factorial : ℝ) * L ^ (n - i)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  refine ⟨C, Finset.sum_nonneg (fun i hi => by positivity), ?_⟩
  intro v hv x hx
  have hcomp (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDeriv ℝ k (v ∘ Φ) x‖ ≤
        (k.factorial : ℝ) * jetNormSum n v (Φ x) * L ^ k := by
    apply norm_iteratedFDeriv_comp_le (contDiff_infty.mp hv k)
      (contDiff_infty.mp hΦ k) le_rfl x
    · intro j hj
      exact norm_iteratedFDeriv_le_jetNormSum n v (Φ x) (hj.trans hk)
    · intro j hj hjk
      exact (hΦb j (hjk.trans hk) x hx).trans
        (by simpa only [pow_one] using (pow_le_pow_right₀ hL hj))
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i A x‖ * ‖iteratedFDeriv ℝ (n - i) (v ∘ Φ) x‖ :=
      norm_iteratedFDeriv_clm_apply (contDiff_infty.mp hA n)
        (contDiff_infty.mp (hv.comp hΦ) n) x le_rfl
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B *
        (((n - i).factorial : ℝ) * jetNormSum n v (Φ x) * L ^ (n - i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      gcongr
      · exact hAb i hi' x hx
      · exact hcomp (n - i) (Nat.sub_le _ _)
    _ = C * jetNormSum n v (Φ x) := by
      simp only [C, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Squaring uses finite Cauchy--Schwarz, so the right side is a sum of
square-integrable endpoint derivatives of orders no greater than n. -/
theorem exists_pointwise_square_bound (A : D → V →L[ℝ] W) (Φ : D → E)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (K : Set D) (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E → V), ContDiff ℝ (⊤ : ℕ∞) v →
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun p => A p (v (Φ p))) x‖ ^ 2 ≤
        C * jetSquareSum n v (Φ x) := by
  obtain ⟨B, hB, hb⟩ := exists_pointwise_jet_bound A Φ hA hΦ K hK n
  refine ⟨B ^ 2 * (n + 1), by positivity, ?_⟩
  intro v hv x hx
  calc
    _ ≤ (B * jetNormSum n v (Φ x)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hb v hv x hx) 2
    _ = B ^ 2 * jetNormSum n v (Φ x) ^ 2 := mul_pow _ _ _
    _ ≤ B ^ 2 * ((n + 1 : ℝ) * jetSquareSum n v (Φ x)) :=
      mul_le_mul_of_nonneg_left (jetNormSum_sq_le n v (Φ x)) (sq_nonneg _)
    _ = _ := by ring

section Integration

variable [MeasurableSpace D] [MeasurableSpace E]

def jetEnergy (ν : Measure E) (n : ℕ) (v : E → V) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ∫ x, ‖iteratedFDeriv ℝ j v x‖ ^ 2 ∂ν

theorem jetEnergy_nonneg (ν : Measure E) (n : ℕ) (v : E → V) :
    0 ≤ jetEnergy ν n v :=
  Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))

theorem jetEnergy_mono (ν : Measure E) (v : E → V) {j n : ℕ} (hjn : j ≤ n) :
    jetEnergy ν j v ≤ jetEnergy ν n v := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (Nat.add_le_add_right hjn 1)
  · intro i hi hni
    exact integral_nonneg (fun _ => sq_nonneg _)

theorem integral_jetSquareSum (ν : Measure E) (n : ℕ) (v : E → V)
    (hv : ∀ j ≤ n, Integrable (fun x => ‖iteratedFDeriv ℝ j v x‖ ^ 2) ν) :
    (∫ x, jetSquareSum n v x ∂ν) = jetEnergy ν n v := by
  exact integral_finsetSum _ (fun j hj => hv j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

theorem integrable_jetSquareSum (ν : Measure E) (n : ℕ) (v : E → V)
    (hv : ∀ j ≤ n, Integrable (fun x => ‖iteratedFDeriv ℝ j v x‖ ^ 2) ν) :
    Integrable (jetSquareSum n v) ν :=
  integrable_finsetSum _ (fun j hj => hv j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- A genuine integral estimate under a genuine measure-preserving map.
Integrability of the output derivative is a conclusion, not a premise.
No higher derivative order or endpoint supremum enters the right side. -/
theorem exists_measurePreserving_energy_bound
    [BorelSpace D] [SecondCountableTopology D]
    [BorelSpace E] [SecondCountableTopology E]
    (A : D → V →L[ℝ] W) (Φ : D → E)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (K : Set D) (hK : IsCompact K) (n : ℕ)
    (μ : Measure D) (ν : Measure E) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hmp : MeasurePreserving Φ μ ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E → V), ContDiff ℝ (⊤ : ℕ∞) v →
      (∀ j ≤ n, Integrable (fun x => ‖iteratedFDeriv ℝ j v x‖ ^ 2) ν) →
      Integrable (fun x => ‖iteratedFDeriv ℝ n (fun p => A p (v (Φ p))) x‖ ^ 2) μ ∧
      (∫ x, ‖iteratedFDeriv ℝ n (fun p => A p (v (Φ p))) x‖ ^ 2 ∂μ) ≤
        C * jetEnergy ν n v := by
  obtain ⟨C, hC, hbound⟩ := exists_pointwise_square_bound A Φ hA hΦ K hK n
  refine ⟨C, hC, ?_⟩
  intro v hv hint
  have hj := integrable_jetSquareSum ν n v hint
  have hjp : Integrable (fun x => jetSquareSum n v (Φ x)) μ :=
    hmp.integrable_comp_of_integrable hj
  have hi : (∫ x, jetSquareSum n v (Φ x) ∂μ) = jetEnergy ν n v := by
    rw [← integral_map hmp.measurable.aemeasurable]
    · rw [hmp.map_eq, integral_jetSquareSum ν n v hint]
    · simpa only [hmp.map_eq] using hj.aestronglyMeasurable
  have hcont : Continuous (fun x =>
      ‖iteratedFDeriv ℝ n (fun p => A p (v (Φ p))) x‖ ^ 2) :=
    ((contDiff_infty.mp (hA.clm_apply (hv.comp hΦ)) n).continuous_iteratedFDeriv
      le_rfl).norm.pow 2
  have hle : ∀ᵐ x ∂μ,
      ‖iteratedFDeriv ℝ n (fun p => A p (v (Φ p))) x‖ ^ 2 ≤
        C * jetSquareSum n v (Φ x) :=
    hμ.mono (fun x hx => hbound v hv x hx)
  have hout : Integrable (fun x =>
      ‖iteratedFDeriv ℝ n (fun p => A p (v (Φ p))) x‖ ^ 2) μ := by
    apply (hjp.const_mul C).mono' hcont.aestronglyMeasurable
    filter_upwards [hle] with x hx
    simpa only [Real.norm_eq_abs, abs_sq] using hx
  refine ⟨hout, (integral_mono_ae hout (hjp.const_mul C) hle).trans_eq ?_⟩
  rw [integral_const_mul, hi]

/-- The same-order estimate simultaneously controls every derivative
through n.  The constant is selected before the endpoint field. -/
theorem exists_measurePreserving_jetEnergy_bound
    [BorelSpace D] [SecondCountableTopology D]
    [BorelSpace E] [SecondCountableTopology E]
    (A : D → V →L[ℝ] W) (Φ : D → E)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (K : Set D) (hK : IsCompact K) (n : ℕ)
    (μ : Measure D) (ν : Measure E) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hmp : MeasurePreserving Φ μ ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E → V), ContDiff ℝ (⊤ : ℕ∞) v →
      (∀ j ≤ n, Integrable (fun x => ‖iteratedFDeriv ℝ j v x‖ ^ 2) ν) →
      (∀ j ≤ n, Integrable
        (fun x => ‖iteratedFDeriv ℝ j (fun p => A p (v (Φ p))) x‖ ^ 2) μ) ∧
      jetEnergy μ n (fun p => A p (v (Φ p))) ≤ C * jetEnergy ν n v := by
  classical
  choose C hC hbound using fun j =>
    exists_measurePreserving_energy_bound A Φ hA hΦ K hK j μ ν hμ hmp
  refine ⟨∑ j ∈ Finset.range (n + 1), C j,
    Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro v hv hint
  have hi (j : ℕ) (hj : j ≤ n) :=
    hbound j v hv (fun k hk => hint k (hk.trans hj))
  refine ⟨fun j hj => (hi j hj).1, ?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), C j * jetEnergy ν n v := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (hi j hjn).2.trans
        (mul_le_mul_of_nonneg_left (jetEnergy_mono ν v hjn) (hC j))
    _ = _ := (Finset.sum_mul _ _ _).symm

end Integration

end FlowAnalysis.DifferentiatedPullback
