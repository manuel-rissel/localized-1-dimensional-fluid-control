module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevInterpolation
public import FlowAnalysis.PhysicalEndpointExtension

@[expose] public section

/-!
# Endpoint continuity from L2 stability and positive-time regularization

At a positive time, local boundedness in twice the target Sobolev order
upgrades actual L2 continuity to continuity in the target order. The high
norm need only be bounded, and is not assumed continuous or convergent.
-/

noncomputable section

namespace FlowAnalysis.EndpointSobolevContinuity

open Set Filter TorusFourier TorusSobolev PhysicalEndpointExtension
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

theorem continuousAt_of_L2_and_bounded_high {X : Type*} [TopologicalSpace X]
    {s r : ℝ} (hrs : r = 2 * s) (f : X → Sobolev s) (g : X → Sobolev r) {x : X}
    (heq : ∀ y, (f y).val = (g y).val)
    (hlow : ContinuousAt (fun y => (f y).val) x)
    (hhigh : ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ‖g y‖ ≤ M) : ContinuousAt f x := by
  subst r
  obtain ⟨M, hM⟩ := hhigh
  apply SobolevInterpolation.tendsto_of_L2_and_bounded_high heq (heq x) hlow
  filter_upwards [hM] with y hy
  exact (norm_sub_le (g y) (g x)).trans (add_le_add hy le_rfl)

theorem continuousAt_of_L2_and_bounded_high_sq {X : Type*} [TopologicalSpace X]
    {s r : ℝ} (hrs : r = 2 * s) (f : X → Sobolev s) (g : X → Sobolev r) {x : X}
    (heq : ∀ y, (f y).val = (g y).val)
    (hlow : ContinuousAt (fun y => (f y).val) x)
    (hhigh : ∃ K : ℝ, ∀ᶠ y in 𝓝 x, ‖g y‖ ^ 2 ≤ K) : ContinuousAt f x := by
  obtain ⟨K, hK⟩ := hhigh
  apply continuousAt_of_L2_and_bounded_high hrs f g heq hlow
  refine ⟨Real.sqrt K, ?_⟩
  filter_upwards [hK] with y hy
  exact Real.le_sqrt_of_sq_le hy

/-- The same statement on the genuine real, weakly solenoidal phase space. -/
theorem phase_continuousAt_of_L2_and_bounded_high_sq {X : Type*} [TopologicalSpace X]
    {s r : ℝ} (hrs : r = 2 * s) (f : X → Phase s) (g : X → Sobolev r) {x : X}
    (heq : ∀ y, (f y).val.val = (g y).val)
    (hlow : ContinuousAt (fun y => (f y).val.val) x)
    (hhigh : ∃ K : ℝ, ∀ᶠ y in 𝓝 x, ‖g y‖ ^ 2 ≤ K) : ContinuousAt f x := by
  apply tendsto_subtype_rng.mpr
  exact continuousAt_of_L2_and_bounded_high_sq hrs (fun y => (f y).val) g heq hlow hhigh

end FlowAnalysis.EndpointSobolevContinuity
