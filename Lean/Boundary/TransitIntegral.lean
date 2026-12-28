module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Transit
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Terminal pairing via the inlet

The change of variables uses the absolute Jacobian of the entrance chart
and a reversal of the time variable. All integrals here use Lebesgue
measure, and the integral over time is an interval integral.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary
namespace Transit

open Set MeasureTheory

variable {Ω : Set Plane} {I : Set ℝ} {Φ : ℝ → Plane → Plane} {ξ : ℝ → Plane}
    {h : ℝ → ℝ} {S : ℝ} {w φ : Plane → ℝ} {p : ℝ → ℝ → ℝ}

/-- The terminal pairing in inlet coordinates. On the part of the inlet reaching the
final slice, `p` is the trace of the backward transported test. No condition
on its values elsewhere is needed, because the inflow vanishes there. -/
theorem terminal_pairing (hS : 0 ≤ S)
    (hD : IsOpen (strip Ω I Φ ξ)) (hbound : ∀ u ∈ strip Ω I Φ ξ, u.1 < S)
    (hbij : BijOn (entrance Φ ξ) (strip Ω I Φ ξ) Ω)
    (hsm : DifferentiableOn ℝ (entrance Φ ξ) (strip Ω I Φ ξ))
    (hjac : ∀ u ∈ strip Ω I Φ ξ,
      |LinearMap.det (fderiv ℝ (entrance Φ ξ) u).toLinearMap| = h u.2)
    (hp : ∀ u ∈ strip Ω I Φ ξ, p (S-u.1) u.2 = φ (entrance Φ ξ u))
    (hwφ : IntegrableOn (fun x => w x * φ x) Ω) :
    (∫ s in (0:ℝ)..S, ∫ y in I, p s y * inflow S Ω I Φ ξ w (s,y) * h y) =
      ∫ x in Ω, w x * φ x := by
  let D := strip Ω I Φ ξ
  let E := entrance Φ ξ
  let A := fderiv ℝ E
  let F : Plane → ℝ := fun u => |(A u).det| • (w (E u) * φ (E u))
  let G : ℝ → ℝ := fun s => ∫ y in I, p s y * inflow S Ω I Φ ξ w (s,y) * h y
  have hh : ∀ u ∈ D, HasFDerivWithinAt E (A u) D u :=
    fun u hu => (hsm.differentiableAt (hD.mem_nhds hu)).hasFDerivAt.hasFDerivWithinAt
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul
    (volume.prod volume) hD.measurableSet hh hbij.injOn (fun x => w x * φ x)
  have hint := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume.prod volume) hD.measurableSet hh hbij.injOn (fun x => w x * φ x)
  have heq : E '' D = Ω := hbij.image_eq
  rw [heq] at hchange hint
  have hF : Integrable (D.indicator F) (volume.prod volume) :=
    (integrable_indicator_iff hD.measurableSet).mpr (hint.mp hwφ)
  have hsub : D ⊆ Ioc 0 S ×ˢ I :=
    fun u hu => ⟨⟨hu.1, (hbound u hu).le⟩, hu.2.1⟩
  have hpoint (t y : ℝ) :
      D.indicator F (t,y) = p (S-t) y * inflow S Ω I Φ ξ w (S-t,y) * h y := by
    have hr : reverseTime S (S-t,y) = (t,y) := by simp [reverseTime]
    by_cases hu : (t,y) ∈ D
    · have hj : |(A (t,y)).det| = h y := hjac (t,y) hu
      have hp' : p (S-t) y = φ (E (t,y)) := hp (t,y) hu
      change _ = _ * (D.indicator (w ∘ E) (reverseTime S (S-t,y))) * _
      rw [hr, indicator_of_mem hu, indicator_of_mem hu, hp']
      simp only [F, smul_eq_mul, hj, Function.comp_apply]
      ring
    · change _ = _ * (D.indicator (w ∘ E) (reverseTime S (S-t,y))) * _
      rw [hr, indicator_of_notMem hu, indicator_of_notMem hu, mul_zero, zero_mul]
  calc
    (∫ s in (0:ℝ)..S, G s) = ∫ t in (0:ℝ)..S, G (S-t) := by
      rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    _ = ∫ t in Ioc 0 S, ∫ y in I, D.indicator F (t,y) := by
      simp only [intervalIntegral.integral_of_le hS, hpoint, G]
    _ = ∫ u in Ioc 0 S ×ˢ I, D.indicator F u ∂(volume.prod volume) :=
      (setIntegral_prod _ hF.integrableOn).symm
    _ = ∫ u in D, F u ∂(volume.prod volume) := by
      rw [setIntegral_indicator hD.measurableSet, inter_eq_self_of_subset_right hsub]
    _ = ∫ x in Ω, w x * φ x := hchange.symm
end Transit
end LocalizedBoundary
