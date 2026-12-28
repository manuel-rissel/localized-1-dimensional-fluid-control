module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevJetComparison

@[expose] public section

/-!
# Genuine same-order Sobolev estimates for weighted torus pullbacks

The geometric input consists of a smooth periodic operator coefficient,
a smooth lattice-equivariant planar transport, and its actual continuous
quotient map preserving Haar measure.  It contains no norm inequality.
The pointwise chain rule, quotient change of variables and physical/Fourier
jet comparisons prove the estimate for the actual Fourier H^n norm.

This is a fixed-transport estimate.  Constructing a flow with the specified
properties, and proving a constant uniform in a time or external parameter,
are separate statements.
-/

noncomputable section

namespace FlowAnalysis.SobolevWeightedPullback

open Set MeasureTheory Periodization LocalTorusForcing TorusFourier TorusSobolev
open CoreTransportSobolev PeriodicJetPullback SobolevJetComparison

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Actual geometric data, with no analytic estimate supplied as a field. -/
structure Data where
  coefficient : Plane → Plane →L[ℝ] Plane
  transport : Plane → Plane
  coefficient_smooth : ContDiff ℝ (⊤ : ℕ∞) coefficient
  transport_smooth : ContDiff ℝ (⊤ : ℕ∞) transport
  coefficient_periodic : ∀ p k, coefficient (p + shift 1 k) = coefficient p
  transport_equivariant : ∀ p k, transport (p + shift 1 k) = transport p + shift 1 k
  quotient : C(Torus, Torus)
  quotient_lift : ∀ p, toTorus (transport p) = quotient (toTorus p)
  preserves_volume : MeasurePreserving quotient (volume : Measure Torus) volume

def weighted (d : Data) (v : Plane → Plane) : Plane → Plane :=
  fun p => d.coefficient p (v (d.transport p))

theorem weighted_contDiff (d : Data) (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) : ContDiff ℝ (⊤ : ℕ∞) (weighted d v) :=
  d.coefficient_smooth.clm_apply (hv.comp d.transport_smooth)

theorem weighted_periodic (d : Data) (v : Plane → Plane)
    (hp : ∀ p k, v (p + shift 1 k) = v p) (p : Plane) (k : Lattice) :
    weighted d v (p + shift 1 k) = weighted d v p := by
  simp only [weighted, d.coefficient_periodic, d.transport_equivariant, hp]

def weightedSobolev (d : Data) (n : ℕ) (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p k, v (p + shift 1 k) = v p) :
    Sobolev (n : ℝ) :=
  planarSobolev n (weighted d v) (weighted_contDiff d v hv) (weighted_periodic d v hp)

/-- The endpoint-independent square-norm estimate has no loss of derivatives. -/
theorem exists_norm_sq_bound (d : Data) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Plane → Plane)
      (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p k, v (p + shift 1 k) = v p),
      ‖weightedSobolev d n v hv hp‖ ^ 2 ≤ C * ‖planarSobolev n v hv hp‖ ^ 2 := by
  obtain ⟨A, hA, ha⟩ := exists_periodic_weighted_jetEnergy_bound
    d.coefficient d.transport d.coefficient_smooth d.transport_smooth
    d.quotient d.preserves_volume d.quotient_lift n
  obtain ⟨B, hB, hb⟩ := exists_physicalJetEnergy_le_sobolev n
  refine ⟨(6 * 3 ^ n) * A * B, by positivity, ?_⟩
  intro v hv hp
  have h := sobolev_sq_le_physicalJetEnergy n (weighted d v)
    (weighted_contDiff d v hv) (weighted_periodic d v hp)
  have ha' : physicalJetEnergy n (weighted d v) ≤ A * physicalJetEnergy n v := ha v hv hp
  calc
    _ ≤ (6 * 3 ^ n) * physicalJetEnergy n (weighted d v) := h
    _ ≤ (6 * 3 ^ n) * (A * physicalJetEnergy n v) :=
      mul_le_mul_of_nonneg_left ha' (by positivity)
    _ ≤ (6 * 3 ^ n) * (A * (B * ‖planarSobolev n v hv hp‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb v hv hp) hA) (by positivity)
    _ = _ := by ring

theorem exists_norm_bound (d : Data) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Plane → Plane)
      (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p k, v (p + shift 1 k) = v p),
      ‖weightedSobolev d n v hv hp‖ ≤ C * ‖planarSobolev n v hv hp‖ := by
  obtain ⟨B, hB, hb⟩ := exists_norm_sq_bound d n
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
  intro v hv hp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg _))).mp
  simpa only [mul_pow, Real.sq_sqrt hB] using hb v hv hp

/-- Applying the actual full Leray projection does not enlarge the bound. -/
theorem exists_projected_norm_bound (d : Data) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Plane → Plane)
      (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p k, v (p + shift 1 k) = v p),
      ‖projection (n : ℝ) (weightedSobolev d n v hv hp)‖ ≤
        C * ‖planarSobolev n v hv hp‖ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_bound d n
  exact ⟨C, hC, fun v hv hp => (projection_norm_le _ _).trans (hb v hv hp)⟩

/-- Two transported endpoints satisfy an actual H^n bound whose constant
depends only on their fixed transports, coefficients and derivative order. -/
theorem exists_two_endpoint_norm_bound (d₀ d₁ : Data) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v₀ v₁ : Plane → Plane)
      (hv₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (hv₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
      (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p)
      (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p),
      ‖weightedSobolev d₀ n v₀ hv₀ hp₀ + weightedSobolev d₁ n v₁ hv₁ hp₁‖ ≤
        C * (‖planarSobolev n v₀ hv₀ hp₀‖ + ‖planarSobolev n v₁ hv₁ hp₁‖) := by
  obtain ⟨A, hA, ha⟩ := exists_norm_bound d₀ n
  obtain ⟨B, hB, hb⟩ := exists_norm_bound d₁ n
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro v₀ v₁ hv₀ hv₁ hp₀ hp₁
  calc
    _ ≤ ‖weightedSobolev d₀ n v₀ hv₀ hp₀‖ + ‖weightedSobolev d₁ n v₁ hv₁ hp₁‖ :=
      norm_add_le _ _
    _ ≤ A * ‖planarSobolev n v₀ hv₀ hp₀‖ + B * ‖planarSobolev n v₁ hv₁ hp₁‖ :=
      add_le_add (ha v₀ hv₀ hp₀) (hb v₁ hv₁ hp₁)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem exists_two_endpoint_projected_norm_bound (d₀ d₁ : Data) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v₀ v₁ : Plane → Plane)
      (hv₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (hv₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
      (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p)
      (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p),
      ‖projection (n : ℝ)
        (weightedSobolev d₀ n v₀ hv₀ hp₀ + weightedSobolev d₁ n v₁ hv₁ hp₁)‖ ≤
        C * (‖planarSobolev n v₀ hv₀ hp₀‖ + ‖planarSobolev n v₁ hv₁ hp₁‖) := by
  obtain ⟨C, hC, hb⟩ := exists_two_endpoint_norm_bound d₀ d₁ n
  exact ⟨C, hC, fun v₀ v₁ hv₀ hv₁ hp₀ hp₁ =>
    (projection_norm_le _ _).trans (hb v₀ v₁ hv₀ hv₁ hp₀ hp₁)⟩

end FlowAnalysis.SobolevWeightedPullback
