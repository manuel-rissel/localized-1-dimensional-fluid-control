module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalEndpointReplacement

@[expose] public section

/-!
# Rapid physical connections from an actual reference endpoint limit

This is the final two-error argument for a family of actual forced
references. The positive time is chosen using the endpoint convergence
before exact-time replacement is applied to the one selected reference.
The replacement controls need not satisfy any bound uniform in that
singular parameter.

The endpoint limit and availability of the force values are explicit
inputs to this generic lemma. Concrete return applications discharge them
using their actual force formula and the proved hydrodynamic theorem.
-/

noncomputable section

namespace FlowAnalysis.PhysicalReferenceLimits

open Set Filter RealSmoothSobolev TorusSobolev PhysicalForcedReference
open PhysicalControlReachability
open scoped Topology

/-- Selecting the singular time first and replacing its fixed reference
gives an actual controlled endpoint in arbitrarily short positive time. -/
theorem rapid_replacement {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν) (E : Submodule ℝ SmoothField)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (refs : (δ : ℝ) → Reference ν δ) (v : SmoothField) (target : Sobolev (m : ℝ))
    (hstart : ∀ δ > 0, (refs δ).state 0 = v)
    (hlimit : Tendsto (fun δ => realize m ((refs δ).state δ)) (𝓝[>] 0) (𝓝 target))
    (hforce : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ,
      (reachability D m E).Available
        (projection (m : ℝ) (realize m (field (refs δ).force t))))
    (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ T : ℝ, 0 < T ∧ T < τ ∧ ∃ y : Sobolev (m : ℝ),
      Reaches m ν E T (realize m v) y ∧ ‖y - target‖ < ε := by
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ‖realize m ((refs δ).state δ) - target‖ < ε / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hlimit.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < τ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hτ)
  have hpositive : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδτ, hclose⟩ := (hpositive.and (hsmall.and hnear)).exists
  obtain ⟨y, hreach, herror⟩ := PhysicalEndpointReplacement.exact_time_replacement
    D m hm hν E (refs δ) hδ Φ hΦ hcontinuous
    (hjoint _ ((refs δ).state_mem_smoothStates m ⟨hδ.le, le_rfl⟩))
    (hforce δ hδ) (ε / 2) (by positivity)
  rw [hstart δ hδ] at hreach
  refine ⟨δ, hδ, hδτ, y, hreach, ?_⟩
  calc
    ‖y - target‖ ≤ ‖y - realize m ((refs δ).state δ)‖ +
        ‖realize m ((refs δ).state δ) - target‖ := by
      simpa only [dist_eq_norm] using dist_triangle y (realize m ((refs δ).state δ)) target
    _ < ε := by linarith

end FlowAnalysis.PhysicalReferenceLimits
