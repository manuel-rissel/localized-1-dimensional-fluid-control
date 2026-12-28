module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Periodization

@[expose] public section

/-!
# Integral preservation for a localized packet in a centered period cell

Under the explicit support margin `B < L/2`, periodization agrees pointwise
with the original test throughout the centered cell. Both relevant integrals
are integrable, and support containment proves that their actual values
agree. This is a local packet theorem, not an assumed general unfolding
formula for arbitrary quotient Haar integrals.
-/

open Set MeasureTheory
open scoped Topology

namespace FlowAnalysis.LocalizedPeriodizationIntegral

open FlowAnalysis.Periodization

abbrev Plane := ℝ × ℝ

def centeredCell (L : ℝ) : Set Plane := Metric.closedBall (0 : Plane) (L / 2)

theorem centeredCell_eq_square (L : ℝ) :
    centeredCell L = Icc (-(L / 2), -(L / 2)) (L / 2, L / 2) := by
  ext p
  rcases p with ⟨x, y⟩
  simp only [centeredCell, Metric.mem_closedBall, dist_zero_right, Prod.norm_def,
    Real.norm_eq_abs, max_le_iff, abs_le, mem_Icc, Prod.mk_le_mk]
  tauto

theorem periodize_eq_on_centeredCell {L B : ℝ} (hL : 0 < L) (hsmall : B < L / 2)
    {f : Plane → ℝ} (hs : ∀ p, f p ≠ 0 → ‖p‖ ≤ B) :
    EqOn (periodize L f) f (centeredCell L) := by
  intro p hp
  have hp' : ‖p‖ ≤ L / 2 := by simpa only [centeredCell, Metric.mem_closedBall,
    dist_zero_right] using hp
  exact periodize_eq_of_support_margin hL hs p (by linarith)

/-- Actual integrability and exact integral preservation are both conclusions. -/
theorem integrable_and_integral_periodize_centeredCell {L B : ℝ}
    (hL : 0 < L) (hsmall : B < L / 2) {f : Plane → ℝ}
    (hs : ∀ p, f p ≠ 0 → ‖p‖ ≤ B) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Integrable f ∧ IntegrableOn (periodize L f) (centeredCell L) ∧
      (∫ p in centeredCell L, periodize L f p) = ∫ p, f p := by
  have hc := hasCompactSupport_of_support_bound hs
  refine ⟨hf.continuous.integrable_of_hasCompactSupport hc,
    (contDiff_periodize hL hc hf).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _), ?_⟩
  calc
    _ = ∫ p in centeredCell L, f p := setIntegral_congr_fun measurableSet_closedBall
      (periodize_eq_on_centeredCell hL hsmall hs)
    _ = ∫ p, f p := setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
      by_contra hn
      apply hp
      change dist p (0 : Plane) ≤ L / 2
      rw [dist_zero_right]
      exact (hs p hn).trans hsmall.le)

theorem integral_periodize_centeredCell_eq_zero {L B : ℝ}
    (hL : 0 < L) (hsmall : B < L / 2) {f : Plane → ℝ}
    (hs : ∀ p, f p ≠ 0 → ‖p‖ ≤ B) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hmean : (∫ p, f p) = 0) : (∫ p in centeredCell L, periodize L f p) = 0 :=
  (integrable_and_integral_periodize_centeredCell hL hsmall hs hf).2.2.trans hmean

end FlowAnalysis.LocalizedPeriodizationIntegral
