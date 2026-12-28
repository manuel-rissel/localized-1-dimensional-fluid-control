module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalReturnForce
public import FlowAnalysis.PhysicalReturnReference
public import FlowAnalysis.PhysicalHydrodynamicConvergence

@[expose] public section

/-!
# The actual local return has the translated-vortex limit

The same jointly smooth physical force drives the actual forced solution
at every Sobolev order. Its exact rescaling identity matches the physical
background and the independently constructed linearized return.

All divergence identities, genuine temporal derivatives, linearized
equations, endpoint identities and fixed compact-time bounds are discharged
from those constructions. The nonlinear remainder and its high norm bound
are derived from the actual solution by the hydrodynamic convergence
theorem. The sole existence input is standard smooth forced evolution;
no remainder equation, stability estimate or limit is assumed.
-/

noncomputable section

namespace FlowAnalysis.PhysicalReturnLimit

open Set Filter RealSmoothSobolev TorusSobolev PhysicalStress
open PhysicalReturnReference PhysicalHydrodynamicRemainder
open CoreTransportSobolev
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- The remainder extracted from the actual physical solution converges
uniformly through the full return interval to the constructed linearized
solution. Only standard smooth forced existence remains an input. -/
theorem remainder_tendstoUniformlyOn {ν : ℝ} (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 2 ≤ m) (hν : 0 ≤ ν) {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (v : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    TendstoUniformlyOn
      (fun δ t => realize m (remainder (background ha z)
        (PhysicalReturnForce.reference D v hv ha hR amp δ z).state δ t))
      (fun t => realize m (state ha hR amp z v t)) (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
  apply PhysicalHydrodynamicConvergence.remainder_tendstoUniformlyOn m hm hν
    (background ha z) (state ha hR amp z v)
    (fun n => backgroundDerivative n ha z)
    (fun n => stateDerivative n ha hR amp z v)
    (fun n => InjectedVortexPath.source n hR amp)
    (fun δ => PhysicalReturnForce.reference D v hv ha hR amp δ z)
  · exact fun t _ p => background_divergence ha z t p
  · exact fun t _ p => state_divergence ha hR amp z v t p
  · exact fun n t _ => background_hasDerivAt n ha z t
  · exact fun n t _ => state_hasDerivAt n ha hsmall hR amp z hz v hv t
  · exact background_zero ha z
  · intro δ _
    rw [PhysicalReturnForce.reference_initial, state_initial ha hR amp z v hv]
  · intro n δ hδ t _
    rw [PhysicalReturnForce.reference_force, backgroundDerivative_eq]
    exact PhysicalReturnForce.projected_at_scaled_time n ha hR hδ.ne' ν amp z t
  · exact fun n t _ => state_equation n ha hR amp z v t
  · exact fun n => (InjectedVortexPath.source_contDiff n hR amp).continuous.continuousOn
  · obtain ⟨K, hK, hbound⟩ := exists_background_derivative_bound ha z
    exact ⟨K, hK, fun t ht => hbound t ⟨ht.1, ht.2.le⟩⟩

/-- At the actual final time delta, the physical solution tends to the
initial velocity plus the translated vortex. The return background has
vanished there, so this is a limit of the actual solution endpoints. -/
theorem endpoint_tendsto {ν : ℝ} (D : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 2 ≤ m) (hν : 0 ≤ ν) {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (v : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    Tendsto (fun δ => realize m
      ((PhysicalReturnForce.reference D v hv ha hR amp δ z).state δ))
      (𝓝[>] 0) (𝓝 (realize m v + amp • centeredSobolev m hR z)) := by
  have h := (remainder_tendstoUniformlyOn D m hm hν ha hsmall hR amp z hz v hv).tendsto_at
    (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  simpa only [remainder_terminal (background ha z) _ _ (background_one ha z),
    state_terminal ha hR amp z v hv, map_add, map_smul, realize_vortex] using h

end FlowAnalysis.PhysicalReturnLimit
