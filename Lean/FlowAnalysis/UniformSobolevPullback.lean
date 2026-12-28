module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevWeightedPullback

@[expose] public section

/-!
# Uniform same-order Sobolev bounds on compact parameter sets

Joint smoothness of the fixed coefficient and transport gives one constant
for a compact set of parameters, before either parameter or endpoint field
is chosen.  Spatial derivatives of a slice are bounded by the actual joint
derivative tensor, using its restriction to the spatial linear isometry.
Thus the compactness argument never differentiates the endpoint beyond n.

The geometric Data explicitly requires the actual quotient transport
to preserve Haar measure.  This module supplies the uniform norm estimate,
not the construction or Liouville theorem for the underlying fluid flow.
-/

noncomputable section

namespace FlowAnalysis.UniformSobolevPullback

open Set MeasureTheory Periodization TorusFourier TorusSobolev CoreTransportSobolev
open DifferentiatedPullback PeriodicJetPullback SobolevJetComparison SobolevWeightedPullback

abbrev Plane := ℝ × ℝ

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Restricting the joint derivative to a fixed parameter slice has operator
norm at most the original derivative tensor's norm. -/
theorem norm_iteratedFDeriv_slice_le
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : P × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (p : P) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => F (p, y)) x‖ ≤ ‖iteratedFDeriv ℝ n F (p, x)‖ := by
  let g : E →ₗᵢ[ℝ] P × E :=
    { toLinearMap := LinearMap.inr ℝ P E
      norm_map' := fun y => by simp }
  let G : P × E → V := fun q => F ((p, 0) + q)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := hF.comp (contDiff_const.add contDiff_id)
  have hs : (fun y => F (p, y)) = G ∘ g := by
    funext y
    simp [G, g]
  have he := g.toContinuousLinearMap.iteratedFDeriv_comp_right
    (contDiff_infty.mp hG n) x le_rfl
  simp only [LinearIsometry.coe_toContinuousLinearMap] at he
  rw [hs, he]
  have h := (iteratedFDeriv ℝ n G (g x)).norm_compContinuous_linearIsometry_le
    (fun _ : Fin n => g)
  simpa only [G, iteratedFDeriv_comp_add_left, g, LinearIsometry.coe_mk,
    LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h

/-- The constant controls a fixed derivative order uniformly on the compact
parameter set and is independent of the periodic endpoint field. -/
theorem exists_uniform_derivative_energy_bound (d : P → Data)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d q.1).coefficient q.2))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d q.1).transport q.2))
    (S : Set P) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ (v : Plane → Plane),
      ContDiff ℝ (⊤ : ℕ∞) v → (∀ x k, v (x + shift 1 k) = v x) →
      (∫ x in cell 1, ‖iteratedFDeriv ℝ n (weighted (d p) v) x‖ ^ 2) ≤
        C * physicalJetEnergy n v := by
  obtain ⟨C, hC, hb⟩ := exists_pointwise_square_bound
    (fun q : P × Plane => (d q.1).coefficient q.2)
    (fun q : P × Plane => (d q.1).transport q.2) hA hΦ
    (S ×ˢ cell 1) (hS.prod (isCompact_cell 1)) n
  refine ⟨C, hC, ?_⟩
  intro p hpS v hv hp
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane =>
      (d q.1).coefficient q.2 (v ((d q.1).transport q.2))) :=
    hA.clm_apply (hv.comp hΦ)
  have hpoint (x : Plane) (hx : x ∈ cell 1) :
      ‖iteratedFDeriv ℝ n (weighted (d p) v) x‖ ^ 2 ≤
        C * jetSquareSum n v ((d p).transport x) := by
    have hs := norm_iteratedFDeriv_slice_le _ hF p x n
    exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans (hb v hv (p, x) ⟨hpS, hx⟩)
  have hout := integrable_jet_derivative_sq n _ (weighted_contDiff (d p) v hv)
  have hj : IntegrableOn (fun x => jetSquareSum n v ((d p).transport x)) (cell 1) := by
    apply integrable_finsetSum
    intro j _
    exact ((((contDiff_infty.mp hv j).continuous_iteratedFDeriv le_rfl).comp
      (d p).transport_smooth.continuous).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_cell 1)
  calc
    _ ≤ ∫ x in cell 1, C * jetSquareSum n v ((d p).transport x) :=
      setIntegral_mono_on hout (hj.const_mul C) (isCompact_cell 1).measurableSet hpoint
    _ = _ := by
      rw [integral_const_mul, integral_transported_jetSquareSum
        (d p).transport (d p).transport_smooth.continuous (d p).quotient
        (d p).preserves_volume (d p).quotient_lift n v hv hp]
      rfl

theorem exists_uniform_jetEnergy_bound (d : P → Data)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d q.1).coefficient q.2))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d q.1).transport q.2))
    (S : Set P) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ (v : Plane → Plane),
      ContDiff ℝ (⊤ : ℕ∞) v → (∀ x k, v (x + shift 1 k) = v x) →
      physicalJetEnergy n (weighted (d p) v) ≤ C * physicalJetEnergy n v := by
  classical
  choose C hC hb using fun j => exists_uniform_derivative_energy_bound d hA hΦ S hS j
  refine ⟨∑ j ∈ Finset.range (n + 1), C j,
    Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro p hpS v hv hp
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), C j * physicalJetEnergy n v := by
      unfold physicalJetEnergy jetEnergy
      apply Finset.sum_le_sum
      intro j hj
      exact (hb j p hpS v hv hp).trans (mul_le_mul_of_nonneg_left
        (jetEnergy_mono _ v (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (hC j))
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- A genuine Fourier H^n estimate uniform in every parameter in S.  The
constant is selected before both the parameter and the endpoint field. -/
theorem exists_uniform_norm_sq_bound (d : P → Data)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d q.1).coefficient q.2))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d q.1).transport q.2))
    (S : Set P) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ (v : Plane → Plane)
      (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ x k, v (x + shift 1 k) = v x),
      ‖weightedSobolev (d p) n v hv hp‖ ^ 2 ≤ C * ‖planarSobolev n v hv hp‖ ^ 2 := by
  obtain ⟨A, hA₀, ha⟩ := exists_uniform_jetEnergy_bound d hA hΦ S hS n
  obtain ⟨B, hB, hb⟩ := exists_physicalJetEnergy_le_sobolev n
  refine ⟨(6 * 3 ^ n) * A * B, by positivity, ?_⟩
  intro p hpS v hv hp
  calc
    _ ≤ (6 * 3 ^ n) * physicalJetEnergy n (weighted (d p) v) :=
      sobolev_sq_le_physicalJetEnergy n _ (weighted_contDiff (d p) v hv)
        (weighted_periodic (d p) v hp)
    _ ≤ (6 * 3 ^ n) * (A * physicalJetEnergy n v) :=
      mul_le_mul_of_nonneg_left (ha p hpS v hv hp) (by positivity)
    _ ≤ (6 * 3 ^ n) * (A * (B * ‖planarSobolev n v hv hp‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb v hv hp) hA₀) (by positivity)
    _ = _ := by ring

theorem exists_uniform_norm_bound (d : P → Data)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d q.1).coefficient q.2))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d q.1).transport q.2))
    (S : Set P) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ (v : Plane → Plane)
      (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ x k, v (x + shift 1 k) = v x),
      ‖weightedSobolev (d p) n v hv hp‖ ≤ C * ‖planarSobolev n v hv hp‖ := by
  obtain ⟨B, hB, hb⟩ := exists_uniform_norm_sq_bound d hA hΦ S hS n
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
  intro p hpS v hv hp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg _))).mp
  simpa only [mul_pow, Real.sq_sqrt hB] using hb p hpS v hv hp

theorem exists_uniform_projected_norm_bound (d : P → Data)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d q.1).coefficient q.2))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d q.1).transport q.2))
    (S : Set P) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ (v : Plane → Plane)
      (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ x k, v (x + shift 1 k) = v x),
      ‖projection (n : ℝ) (weightedSobolev (d p) n v hv hp)‖ ≤
        C * ‖planarSobolev n v hv hp‖ := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_norm_bound d hA hΦ S hS n
  exact ⟨C, hC, fun p hpS v hv hp => (projection_norm_le _ _).trans (hb p hpS v hv hp)⟩

/-- The two-endpoint characteristic formula is bounded uniformly over the
compact parameter set in the same actual Sobolev order as its endpoints. -/
theorem exists_uniform_two_endpoint_norm_bound (d₀ d₁ : P → Data)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d₀ q.1).coefficient q.2))
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d₁ q.1).coefficient q.2))
    (hΦ₀ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d₀ q.1).transport q.2))
    (hΦ₁ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d₁ q.1).transport q.2))
    (S : Set P) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ (v₀ v₁ : Plane → Plane)
      (hv₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (hv₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
      (hp₀ : ∀ x k, v₀ (x + shift 1 k) = v₀ x)
      (hp₁ : ∀ x k, v₁ (x + shift 1 k) = v₁ x),
      ‖weightedSobolev (d₀ p) n v₀ hv₀ hp₀ + weightedSobolev (d₁ p) n v₁ hv₁ hp₁‖ ≤
        C * (‖planarSobolev n v₀ hv₀ hp₀‖ + ‖planarSobolev n v₁ hv₁ hp₁‖) := by
  obtain ⟨A, hA, ha⟩ := exists_uniform_norm_bound d₀ hA₀ hΦ₀ S hS n
  obtain ⟨B, hB, hb⟩ := exists_uniform_norm_bound d₁ hA₁ hΦ₁ S hS n
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro p hpS v₀ v₁ hv₀ hv₁ hp₀ hp₁
  calc
    _ ≤ ‖weightedSobolev (d₀ p) n v₀ hv₀ hp₀‖ +
        ‖weightedSobolev (d₁ p) n v₁ hv₁ hp₁‖ := norm_add_le _ _
    _ ≤ A * ‖planarSobolev n v₀ hv₀ hp₀‖ + B * ‖planarSobolev n v₁ hv₁ hp₁‖ :=
      add_le_add (ha p hpS v₀ hv₀ hp₀) (hb p hpS v₁ hv₁ hp₁)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem exists_uniform_two_endpoint_projected_norm_bound (d₀ d₁ : P → Data)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d₀ q.1).coefficient q.2))
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d₁ q.1).coefficient q.2))
    (hΦ₀ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d₀ q.1).transport q.2))
    (hΦ₁ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => (d₁ q.1).transport q.2))
    (S : Set P) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ (v₀ v₁ : Plane → Plane)
      (hv₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (hv₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
      (hp₀ : ∀ x k, v₀ (x + shift 1 k) = v₀ x)
      (hp₁ : ∀ x k, v₁ (x + shift 1 k) = v₁ x),
      ‖projection (n : ℝ) (weightedSobolev (d₀ p) n v₀ hv₀ hp₀ +
        weightedSobolev (d₁ p) n v₁ hv₁ hp₁)‖ ≤
        C * (‖planarSobolev n v₀ hv₀ hp₀‖ + ‖planarSobolev n v₁ hv₁ hp₁‖) := by
  obtain ⟨C, hC, hb⟩ :=
    exists_uniform_two_endpoint_norm_bound d₀ d₁ hA₀ hA₁ hΦ₀ hΦ₁ S hS n
  exact ⟨C, hC, fun p hpS v₀ v₁ hv₀ hv₁ hp₀ hp₁ =>
    (projection_norm_le _ _).trans (hb p hpS v₀ v₁ hv₀ hv₁ hp₀ hp₁)⟩

end FlowAnalysis.UniformSobolevPullback
