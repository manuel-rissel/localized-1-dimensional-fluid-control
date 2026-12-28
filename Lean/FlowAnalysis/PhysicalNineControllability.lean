module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalNineActuators
public import FlowAnalysis.PhysicalConstantForceMean
public import FlowAnalysis.PhysicalSevenControllability

@[expose] public section

/-!
# Prescribed-time control with nine localized physical profiles

The first half of the prescribed time is used for one fixed physical force
formed from the two normalized mean profiles. The actual constant-force
solution has exactly the desired terminal mean by the proved physical
momentum balance. The second half uses the seven-profile same-mean theorem
from that actual intermediate velocity to the target.

The two actual physical trajectories concatenate at their common endpoint.
The fixed seven-dimensional force span is included in the fixed
nine-profile span. Consequently arbitrary smooth solenoidal endpoints are
approximately connected at the prescribed time with nine literal bounded
measurable coefficients and localized physical forcing before projection.
The statements take the same standard solution and free-endpoint
continuity parameters as the seven-profile theorem.
-/

noncomputable section

namespace FlowAnalysis.PhysicalNineControllability

open Set RealSmoothSobolev TorusSobolev PhysicalStress PhysicalMean
open PhysicalControlReachability PhysicalNineActuators

abbrev Plane := ℝ × ℝ

/-- One actual constant-force interval adjusts the physical mean exactly,
using only the two fixed normalized localized mean profiles. -/
theorem mean_adjustment {ν : ℝ} (C : DirectPhysicalAvailability.ConstantForceData ν)
    (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (v₀ v₁ : SmoothField) (h₀ : ∀ p, divergence (v₀ : Plane → Plane) p = 0)
    {S : ℝ} (hS : 0 < S) :
    ∃ w : SmoothField,
      (∀ p, divergence (w : Plane → Plane) p = 0) ∧
      physicalMean (w : Plane → Plane) = physicalMean (v₁ : Plane → Plane) ∧
      Reaches m ν (physicalSpace ha hR) S (realize m v₀) (realize m w) := by
  let q : Plane := S⁻¹ •
    (physicalMean (v₁ : Plane → Plane) - physicalMean (v₀ : Plane → Plane))
  let f := meanForce ha q
  let w := C.curve v₀ f S
  refine ⟨w, C.divergence v₀ f h₀ S, ?_, ?_⟩
  · change physicalMean (C.curve v₀ (meanForce ha q) S : Plane → Plane) = _
    rw [PhysicalConstantForceMean.curve_physicalMean C v₀ (meanForce ha q) h₀ hS.le,
      meanForce_mean]
    dsimp only [q]
    rw [smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
    abel
  · exact PhysicalConstantForceMean.reaches C m (physicalSpace ha hR) v₀ f h₀
      (meanForce_mem ha hR q) hS.le

/-- Arbitrary smooth solenoidal velocities can be approximated at every
prescribed positive time using this fixed nine-profile physical span.
There is no equality-of-means restriction on the two endpoints. -/
theorem exact_time_arbitrary_mean {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (v₀ v₁ : SmoothField)
    (h₀ : ∀ p, divergence (v₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (v₁ : Plane → Plane) p = 0)
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      Reaches m ν (physicalSpace ha hR) T (realize m v₀) y ∧
        ‖y - realize m v₁‖ < ε := by
  have hhalf : 0 < T / 2 := by positivity
  obtain ⟨w, hwdiv, hwmean, hfirst⟩ := mean_adjustment C m ha hR v₀ v₁ h₀ hhalf
  obtain ⟨y, hsecond, hclose⟩ :=
    PhysicalSevenControllability.exact_time_same_mean C D m hm hν ha hR hRa hsmall
      Φ hΦ hcontinuous hjoint w v₁ hwdiv h₁ hwmean.symm (T / 2) ε hhalf hε
  have hsecond' := hsecond.enlarge (seven_le_physicalSpace ha hR)
  refine ⟨y, ?_, hclose⟩
  convert hfirst.concatenate hsecond' using 1
  ring

/-- Nine literal bounded measurable scalar controls realize the
prescribed-time approximation. Their actual applied physical force is
localized in the same fixed spatial set at every time. -/
theorem exact_time_localized_controls {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν)
    (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4)
    (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (v₀ v₁ : SmoothField)
    (h₀ : ∀ p, divergence (v₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (v₁ : Plane → Plane) p = 0)
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      ∃ w : PhysicalControlWords.Trajectory m ν (physicalSpace ha hR) T (realize m v₀) y,
        ∃ c : ℝ → Fin 9 → ℝ,
          PhysicalActuatorCoefficients.IsAdmissible T w.switches c ∧
            (∀ t, w.force t = ∑ i, c t i • actuator ha hR i) ∧
            (∀ t p, LocalTorusForcing.toTorus p ∉ ActuatorLocalization.localizationSet a →
              (w.force t : Plane → Plane) p = 0) ∧
            ‖y - realize m v₁‖ < ε := by
  obtain ⟨y, hreach, hclose⟩ := exact_time_arbitrary_mean C D m hm hν ha hR hRa hsmall
    Φ hΦ hcontinuous hjoint v₀ v₁ h₀ h₁ T ε hT hε
  obtain ⟨w, c, hc, hrec⟩ :=
    PhysicalActuatorCoefficients.reaches_exists_trajectory_coefficients m
      (actuator ha hR) hreach (PhysicalPhaseSpace.realize_mem_smoothStates m v₀ h₀)
  refine ⟨y, w, c, hc, hrec, ?_, hclose⟩
  intro t p hp
  exact physicalSpace_vanishes_outside ha hR (by linarith)
    (w.force t) (w.force_mem t) p hp

end FlowAnalysis.PhysicalNineControllability
