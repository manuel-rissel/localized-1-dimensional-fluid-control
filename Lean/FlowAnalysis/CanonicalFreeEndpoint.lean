module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RegularizingEndpointMap
public import FlowAnalysis.RegularizingFreeExistence
public import FlowAnalysis.EndpointSobolevContinuity
public import FlowAnalysis.SmoothEndpointStabilityLimit

@[expose] public section

/-!
# The actual free endpoint map and its required continuity properties

The map is constructed from the canonical regularizing free curve. Its
fixed-time continuity follows from actual L2 stability and uniform
positive-time H(2m) bounds. At a smooth initial state, the genuine smooth
reference stability estimate passes through the canonical Fourier
approximations and proves joint continuity at time zero.
-/

noncomputable section

namespace FlowAnalysis.CanonicalFreeEndpoint

open Set Filter TorusFourier TorusSobolev RealSmoothSobolev
open PhysicalEndpointExtension PhysicalSobolevLowering RoughPhysicalTrajectories
open RegularizingEndpointMap SobolevFourierTail DerivativeEnergyNorm PhysicalFreeStability
open scoped Topology NNReal

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

def endpoint {ν : ℝ} (hν : 0 < ν) (D : SmoothFreeEvolution.Data ν) (m : ℕ) :
    ℝ≥0 → Phase (m : ℝ) → Phase (m : ℝ) :=
  RegularizingEndpointMap.endpoint (RegularizingFreeExistence.curve hν D) m

@[simp] theorem endpoint_zero {ν : ℝ} (hν : 0 < ν) (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (x : Phase (m : ℝ)) : endpoint hν D m 0 x = x :=
  RegularizingEndpointMap.endpoint_zero _ m x

theorem endpoint_compatible {ν : ℝ} (hν : 0 < ν) (D : SmoothFreeEvolution.Data ν) (m : ℕ) :
    Compatible D m (endpoint hν D m) :=
  RegularizingEndpointMap.endpoint_compatible (RegularizingFreeExistence.curve hν D) D m
    (fun v hv _ ht => RegularizingFreeExistence.smoothState_eq_of_smooth hν D v hv ht)

/-- Every nonnegative-time endpoint is continuous on the full genuine
real solenoidal phase space, including nonsmooth initial states. -/
theorem endpoint_continuous {ν : ℝ} (hν : 0 < ν) (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (t : ℝ≥0) : Continuous (endpoint hν D m t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases ht : 0 < (t : ℝ)
  · apply EndpointSobolevContinuity.phase_continuousAt_of_L2_and_bounded_high_sq
      (s := (m : ℝ)) (r := ((2 * m : ℕ) : ℝ)) (by norm_num)
      (endpoint hν D m t)
      (fun y => realize (2 * m) ((RegularizingFreeExistence.curve hν D (lowerPhase m y)).smoothState t))
    · intro y
      rw [endpoint, RegularizingEndpointMap.endpoint_pos _ m ht,
        PhysicalEndpointExtension.ofSmooth_coe, realize_underlying, realize_underlying]
    · exact RegularizingEndpointMap.endpoint_L2_continuousAt
        (RegularizingFreeExistence.curve hν D) hν m t x
    · let R := (‖(lowerPhase m x).val‖ + 1) ^ 2
      obtain ⟨K, _, hKb⟩ := RegularizingFreeExistence.delayed_bound hν D (2 * m)
        (a := (t : ℝ)) (b := (t : ℝ)) (R := R) ht le_rfl (sq_nonneg _)
      refine ⟨K, ?_⟩
      have hc : Continuous (fun y : Phase (m : ℝ) => ‖(lowerPhase m y).val‖) :=
        (continuous_subtype_val.comp (lowerPhase_continuous m)).norm
      have hl := (hc.tendsto x).eventually_lt_const
        (by linarith : ‖(lowerPhase m x).val‖ < ‖(lowerPhase m x).val‖ + 1)
      filter_upwards [hl] with y hy
      have hpow : ‖(lowerPhase m y).val‖ ^ 2 ≤ R :=
        pow_le_pow_left₀ (norm_nonneg _) hy.le 2
      exact hKb (lowerPhase m y) hpow t ⟨le_rfl, le_rfl⟩
  · have ht0 : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.property
    have hz : t = 0 := Subtype.ext ht0
    subst t
    have heq : endpoint hν D m 0 = fun y => y := funext (endpoint_zero hν D m)
    rw [heq]
    exact continuous_id.continuousAt

/-- The L2-canonical initial approximations converge in the initial
Sobolev order whenever the original phase belongs to that order. -/
theorem initial_approximation_tendsto (m : ℕ) (x : Phase (m : ℝ)) :
    Tendsto (fun N => realize m (RegularizingFreeExistence.approximation (lowerPhase m x) N))
      atTop (𝓝 x.val) := by
  simpa only [RegularizingFreeExistence.approximation, lowerPhase_underlying] using
    smoothApproximation_box_tendsto m x.val x.property.1

theorem endpoint_approximation_tendsto {ν : ℝ} (hν : 0 < ν)
    (D : SmoothFreeEvolution.Data ν) (m : ℕ) (t : ℝ≥0) (x : Phase (m : ℝ)) :
    Tendsto (fun N => realize m
      (D.curve (RegularizingFreeExistence.approximation (lowerPhase m x) N) t))
      atTop (𝓝 (endpoint hν D m t x).val) := by
  by_cases ht : 0 < (t : ℝ)
  · have h := RegularizingFreeExistence.smooth_approximation_tendstoUniformlyOn hν D
      (lowerPhase m x) (a := (t : ℝ)) (b := (t : ℝ)) ht le_rfl m
    have hp := h.tendsto_at (show (t : ℝ) ∈ Icc (t : ℝ) (t : ℝ) from ⟨le_rfl, le_rfl⟩)
    simpa only [endpoint, RegularizingEndpointMap.endpoint_pos _ m ht,
      PhysicalEndpointExtension.ofSmooth_coe] using hp
  · have ht0 : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.property
    have hz : t = 0 := Subtype.ext ht0
    subst t
    simpa only [NNReal.coe_zero, D.initial, endpoint_zero] using initial_approximation_tendsto m x

/-- The smooth-reference estimate holds for all nearby actual phase
points, without a higher initial norm bound on the perturbed datum. -/
theorem endpoint_reference_stability {ν : ℝ} (hν : 0 < ν)
    (D : SmoothFreeEvolution.Data ν) (m : ℕ) (hm : 4 ≤ m)
    (v : SmoothField) (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ timeThreshold m ‖realize (m + 3) v‖)
    (x : Phase (m : ℝ)) (hx : energyNorm m (x.val - realize m v) < 1) :
    ‖(endpoint hν D m t x).val - realize m (D.curve v t)‖ ≤
      Real.exp (rate m ‖realize (m + 3) v‖ * (t : ℝ)) * energyNorm m (x.val - realize m v) :=
  SmoothEndpointStabilityLimit.norm_stability_of_tendsto D m hm hν.le
    (RegularizingFreeExistence.approximation (lowerPhase m x))
    (RegularizingFreeExistence.approximation_divergence (lowerPhase m x)) v hv
    (norm_nonneg _) (timeThreshold_pos _ _) le_rfl le_rfl ⟨t.property, ht⟩
    (initial_approximation_tendsto m x) (endpoint_approximation_tendsto hν D m t x) hx

/-- Precisely the joint initial-time continuity required in the main
control theorem, proved for the constructed endpoint map. -/
theorem endpoint_joint_zero {ν : ℝ} (hν : 0 < ν) (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) :
    ContinuousAt (fun p : ℝ≥0 × Phase (m : ℝ) => endpoint hν D m p.1 p.2)
      (0, PhysicalEndpointExtension.ofSmooth m v hv) :=
  SmoothEndpointStabilityLimit.joint_zero_of_stability D m (endpoint hν D m) v hv
    (fun t ht x hx => endpoint_reference_stability hν D m hm v hv t ht x hx)

end FlowAnalysis.CanonicalFreeEndpoint
