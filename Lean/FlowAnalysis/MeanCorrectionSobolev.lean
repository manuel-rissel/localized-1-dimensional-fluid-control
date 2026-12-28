module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LocalizedMeanCorrection

@[expose] public section

/-!
# Same-order Sobolev bounds for the actual localized mean correction

The constants below are proved from smooth fixed coefficients on a compact
time set. They are chosen before the transported field and control. The
mean derivative uses the integrated transport equation, so no extra spatial
derivative of the raw path appears in the estimate.
-/

noncomputable section

namespace FlowAnalysis.MeanCorrectionSobolev

open Set Periodization TorusFourier TorusSobolev CoreTransportSobolev PhysicalStress
open GlobalBackgroundEvolution PhysicalMean PhysicalMeanDerivative SobolevMultiplication
open LocalizedMeanCorrection

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

theorem norm_defect_le (Y : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y))
    (hp : ∀ t p k, Y t (p + shift 1 k) = Y t p) (n : ℕ) (t : ℝ) :
    ‖defect Y m t‖ ≤ ‖m‖ + ‖planarSobolev n (Y t) (slice_contDiff Y hY t) (hp t)‖ :=
  (norm_sub_le _ _).trans (add_le_add le_rfl
    (norm_physicalMean_le_sobolev n (Y t) (slice_contDiff Y hY t) (hp t)))

theorem transportSobolev_eq_multiply (d : Data ω) (Y : Plane → Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (hp : ∀ p k, Y (p + shift 1 k) = Y p)
    (n : ℕ) (t : ℝ) :
    planarSobolev n (transport Y (d.velocity t))
      (transport_contDiff hY (slice_contDiff d.velocity d.smooth t))
      (transport_periodic hp (d.periodic t)) =
      multiplySobolev (jacobian d) (jacobian_smooth d) (jacobian_periodic d) n t Y hY hp := by
  apply planarSobolev_congr
  funext p
  exact (congrArg (fun A : Plane →L[ℝ] Plane => A (Y p)) (jacobian_eq_fderiv d t p)).symm

/-- Genuine same-order correction estimate. The sole evolution premise is
the actual raw transport equation; no estimate of an output is a premise. -/
theorem exists_uniform_correction_bound (d : Data ω) (S : Set ℝ)
    (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y H : ℝ → Plane → Plane) (m : Plane)
      (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y))
      (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
      (hpY : ∀ t p k, Y t (p + shift 1 k) = Y t p)
      (hpH : ∀ t p k, H t (p + shift 1 k) = H t p),
      (∀ t p, deriv (fun s => Y s p) t + transport (d.velocity t) (Y t) p +
        transport (Y t) (d.velocity t) p = H t p) → ∀ t ∈ S,
      ‖fieldSobolev d Y m hY hpY n t‖ + ‖controlSobolev d Y H m hY hH hpH n t‖ ≤
        C * (‖planarSobolev n (Y t) (slice_contDiff Y hY t) (hpY t)‖ +
          ‖planarSobolev n (H t) (slice_contDiff H hH t) (hpH t)‖ + ‖m‖) := by
  obtain ⟨A, hA, ha⟩ := exists_uniform_multiplication_bound (jacobian d)
    (jacobian_smooth d) (jacobian_periodic d) S hS n
  obtain ⟨B, hB, hb⟩ := exists_uniform_coefficient_bound (bumpMatrix d)
    (bumpMatrix_smooth d) (bumpMatrix_periodic d) S hS n
  obtain ⟨D, hD, hd⟩ := exists_uniform_coefficient_bound (correctionMatrix d)
    (correctionMatrix_smooth d) (correctionMatrix_periodic d) S hS n
  refine ⟨1 + B + B * A + D, by positivity, ?_⟩
  intro Y H m hY hH hpY hpH heq t ht
  let yn := ‖planarSobolev n (Y t) (slice_contDiff Y hY t) (hpY t)‖
  let hn := ‖planarSobolev n (H t) (slice_contDiff H hH t) (hpH t)‖
  have hyn : 0 ≤ yn := norm_nonneg _
  have hhn : 0 ≤ hn := norm_nonneg _
  have hl : ‖defect Y m t‖ ≤ ‖m‖ + yn := norm_defect_le Y m hY hpY n t
  have hl' : ‖deriv (defect Y m) t‖ ≤ hn + A * yn := by
    rw [defect_deriv_eq Y H d.velocity m hY (slice_contDiff H hH)
      (slice_contDiff d.velocity d.smooth) hpY d.periodic d.solenoidal heq t]
    calc
      _ ≤ ‖-physicalMean (H t)‖ + ‖physicalMean (transport (Y t) (d.velocity t))‖ :=
        norm_add_le _ _
      _ ≤ hn + ‖planarSobolev n (transport (Y t) (d.velocity t))
          (transport_contDiff (slice_contDiff Y hY t) (slice_contDiff d.velocity d.smooth t))
          (transport_periodic (hpY t) (d.periodic t))‖ := by
        rw [norm_neg]
        exact add_le_add (norm_physicalMean_le_sobolev n (H t) (slice_contDiff H hH t) (hpH t))
          (norm_physicalMean_le_sobolev n _ _ _)
      _ ≤ hn + A * yn := by
        rw [transportSobolev_eq_multiply d (Y t) (slice_contDiff Y hY t) (hpY t) n t]
        exact add_le_add le_rfl (ha t ht (Y t) (slice_contDiff Y hY t) (hpY t))
  have hfield : ‖fieldSobolev d Y m hY hpY n t‖ ≤ yn + B * (‖m‖ + yn) := by
    rw [fieldSobolev_eq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      ((hb t ht (defect Y m t)).trans (mul_le_mul_of_nonneg_left hl hB)))
  have hcontrol : ‖controlSobolev d Y H m hY hH hpH n t‖ ≤
      hn + B * (hn + A * yn) + D * (‖m‖ + yn) := by
    rw [controlSobolev_eq]
    calc
      _ ≤ (‖planarSobolev n (H t) (slice_contDiff H hH t) (hpH t)‖ +
          ‖coefficientSobolev (bumpMatrix d) (bumpMatrix_smooth d) (bumpMatrix_periodic d)
            n t (deriv (defect Y m) t)‖) +
          ‖coefficientSobolev (correctionMatrix d) (correctionMatrix_smooth d)
            (correctionMatrix_periodic d) n t (defect Y m t)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add
        (add_le_add le_rfl ((hb t ht (deriv (defect Y m) t)).trans
          (mul_le_mul_of_nonneg_left hl' hB)))
        ((hd t ht (defect Y m t)).trans (mul_le_mul_of_nonneg_left hl hD))
  change _ ≤ (1 + B + B * A + D) * (yn + hn + ‖m‖)
  have hBA : 0 ≤ B * A := mul_nonneg hB hA
  nlinarith [hfield, hcontrol, norm_nonneg m,
    mul_nonneg hBA hhn, mul_nonneg hD hhn, mul_nonneg hBA (norm_nonneg m)]

end FlowAnalysis.MeanCorrectionSobolev
