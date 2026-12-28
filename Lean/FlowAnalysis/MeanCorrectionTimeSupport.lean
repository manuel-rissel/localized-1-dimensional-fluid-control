module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LocalizedMeanCorrection

@[expose] public section

/-!
# Temporal localization of the actual corrected control

The derivative of the mean defect vanishes whenever the raw control and
background velocity vanish. Thus the correction does not enlarge their
common temporal support. This uses the actual integrated transport equation,
not an imposed support condition on the mean defect or its derivative.
-/

noncomputable section

namespace FlowAnalysis.MeanCorrectionTimeSupport

open Set MeasureTheory Periodization TorusFourier PhysicalStress CoreTransportSobolev
open GlobalBackgroundEvolution PhysicalMean PhysicalMeanDerivative LocalizedMeanCorrection

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

theorem control_eq_zero (d : Data ω) (Y H : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y))
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hpY : ∀ t p k, Y t (p + shift 1 k) = Y t p)
    (heq : ∀ t p, deriv (fun s => Y s p) t + transport (d.velocity t) (Y t) p +
      transport (Y t) (d.velocity t) p = H t p)
    (t : ℝ) (hH0 : H t = 0) (hU0 : d.velocity t = 0) : control d Y H m t = 0 := by
  have hℓ : deriv (defect Y m) t = 0 := by
    rw [defect_deriv_eq Y H d.velocity m hY (slice_contDiff H hH)
      (slice_contDiff d.velocity d.smooth) hpY d.periodic d.solenoidal heq t]
    simp only [hH0, hU0, transport, fderiv_zero, zero_apply,
      physicalMean, Pi.zero_apply, integral_zero, neg_zero, add_zero]
  funext p
  simp only [LocalizedMeanCorrection.control, correctionMatrix, jacobian_eq_fderiv, hH0, hU0, hℓ, Pi.zero_apply,
    map_zero, fderiv_zero, zero_apply, zero_smul, smul_zero, add_zero]

theorem control_time_tsupport_subset (d : Data ω) (Y H : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y))
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hpY : ∀ t p k, Y t (p + shift 1 k) = Y t p)
    (heq : ∀ t p, deriv (fun s => Y s p) t + transport (d.velocity t) (Y t) p +
      transport (Y t) (d.velocity t) p = H t p) :
    tsupport (control d Y H m) ⊆ tsupport H ∪ tsupport d.velocity := by
  apply closure_minimal _ (isClosed_closure.union isClosed_closure)
  intro t ht
  by_contra hn
  apply ht
  exact control_eq_zero d Y H m hY hH hpY heq t
    (image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inl h)))
    (image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inr h)))

end FlowAnalysis.MeanCorrectionTimeSupport
