module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DirectActuatorPulse
public import FlowAnalysis.PhysicalControlReachability

@[expose] public section

/-!
# Direct actuator availability from constant-force evolution

The only standard-theory interface here supplies actual constant-force
Navier--Stokes trajectories and their genuine Sobolev derivative equation.
No limit, reachability, availability, or high-norm estimate is a field of
that interface. `ConstructedSmoothEvolution.constantForce` constructs
its inhabitants for positive viscosity.

The constructed direct pulse estimate gives its endpoint limit. Each fixed
pulse is an actual physical control arc, with its force in the prescribed
physical space. This proves availability of the true Leray projection of
each physical actuator, including actuators which are not solenoidal.
-/

noncomputable section

namespace FlowAnalysis.DirectPhysicalAvailability

open Set Filter
open scoped Topology
open RealSmoothSobolev TorusSobolev PhysicalStress PhysicalQuadratic ViscousProfiles
open PhysicalPhaseSpace PhysicalControlReachability DirectActuatorPulse

abbrev Plane := ℝ × ℝ

/-- Only the standard facts for actual constant physical forcing.
The equation is required only for nonnegative time. The negative-time
extension is arbitrary, spatially smooth and solenoidal; it is not required
to solve backward Navier--Stokes. -/
structure ConstantForceData (ν : ℝ) where
  curve : SmoothField → SmoothField → ℝ → SmoothField
  initial : ∀ v f, curve v f 0 = v
  divergence : ∀ v f : SmoothField,
    (∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) →
    ∀ t p, PhysicalStress.divergence (curve v f t : Plane → Plane) p = 0
  hasDerivAt : ∀ v f : SmoothField,
    (∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) →
    ∀ m t, 0 ≤ t → HasDerivAt (fun s => realize m (curve v f s))
      (PhysicalControlReachability.rhs m ν (curve v f t) f) t

namespace ConstantForceData

variable {ν : ℝ} (C : ConstantForceData ν)

/-- Zero physical forcing gives the same explicit standard free-data
interface, without another existence assumption. -/
def toFreeData : SmoothFreeEvolution.Data ν where
  curve := fun v => C.curve v 0
  initial := fun v => C.initial v 0
  divergence := fun v hv => C.divergence v 0 hv
  hasDerivAt := by
    intro v hv m t ht
    simpa only [PhysicalControlReachability.rhs, SmoothFreeEvolution.rhs,
      map_zero, zero_sub, neg_smul] using C.hasDerivAt v 0 hv m t ht

@[simp] theorem toFreeData_curve (v : SmoothField) (t : ℝ) :
    C.toFreeData.curve v t = C.curve v 0 t := rfl

/-- The physical equation's algebraic form, retaining its actual projected
forcing, viscous term and nonlinear convection. -/
theorem equation (m : ℕ) (v f : SmoothField) (t : ℝ) :
    rhs m ν (C.curve v f t) f +
      ν • viscousSobolev m (C.curve v f t) (smooth _) (periodic _) +
      selfConvection m (C.curve v f t) (smooth _) (periodic _) = projected m f := by
  unfold rhs projected
  abel

/-- The actual small-time pulse family: each member has one fixed original
physical forcing profile, multiplied by the finite amplitude delta inverse. -/
def pulse (v f : SmoothField) (δ t : ℝ) : SmoothField := C.curve v (δ⁻¹ • f) t

theorem pulse_initial (v f : SmoothField) (δ : ℝ) : C.pulse v f δ 0 = v :=
  C.initial v (δ⁻¹ • f)

/-- The endpoint limit is derived from the checked order-delta physical
pulse estimate. It is not a premise of the standard solution interface. -/
theorem pulse_endpoint_tendsto (m : ℕ) (f v : SmoothField) (hν : 0 ≤ ν)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) :
    Tendsto (fun δ : ℝ => realize m (C.pulse v f δ δ)) (𝓝[>] 0)
      (𝓝 (realize m v + projected m f)) := by
  apply DirectActuatorPulse.endpoint_tendsto m (m + 4) (by omega) (by omega)
    (C.pulse v f)
    (fun δ t => rhs m ν (C.pulse v f δ t) (δ⁻¹ • f))
    (fun δ t => rhs (m + 4) ν (C.pulse v f δ t) (δ⁻¹ • f)) f v hν
  · intro δ t p
    exact C.divergence v (δ⁻¹ • f) hv t p
  · intro δ _ t ht
    exact C.hasDerivAt v (δ⁻¹ • f) hv m t ht.1
  · intro δ _ t ht
    exact C.hasDerivAt v (δ⁻¹ • f) hv (m + 4) t ht.1
  · intro δ _
    exact C.pulse_initial v f δ
  · intro δ _ t _
    simpa only [pulse, projected_smul] using C.equation m v (δ⁻¹ • f) t
  · intro δ _ t _
    simpa only [pulse, projected_smul] using C.equation (m + 4) v (δ⁻¹ • f) t

/-- Each fixed direct pulse is an actual physical controlled trajectory.
The physical force belongs to E before applying the Leray projector. -/
theorem pulse_reaches (m : ℕ) (E : Submodule ℝ SmoothField) (v f : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) (hf : f ∈ E)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Reaches m ν E δ (realize m v) (realize m (C.pulse v f δ δ)) := by
  have h := constant_force_reaches m ν E hδ (C.pulse v f δ) (δ⁻¹ • f)
    (E.smul_mem δ⁻¹ hf) (fun t => rhs m ν (C.pulse v f δ t) (δ⁻¹ • f))
    (fun t _ => C.divergence v (δ⁻¹ • f) hv t)
    (fun t ht => C.hasDerivAt v (δ⁻¹ • f) hv m t ht.1)
    (fun t _ => C.equation m v (δ⁻¹ • f) t)
  simpa only [pulse_initial] using h

end ConstantForceData

/-- Every original physical actuator has an available projected direction
for the actual finite-arc reachability relation. All pulse estimates and
the association of pulses with reachability are proved above. -/
theorem available_projected {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (C : ConstantForceData ν) (m : ℕ) (E : Submodule ℝ SmoothField)
    (hν : 0 ≤ ν) (f : SmoothField) (hf : f ∈ E) :
    (reachability D m E).Available (projected m f) := by
  intro x hx a ε hε τ hτ
  obtain ⟨v, hv, rfl⟩ := hx
  have hlim := C.pulse_endpoint_tendsto m (a • f) v hν hv
  rw [projected_smul] at hlim
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ‖realize m (C.pulse v (a • f) δ δ) - (realize m v + a • projected m f)‖ < ε := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hlim.eventually (Metric.ball_mem_nhds _ hε)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < τ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hτ)
  have hpositive : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδτ, hclose⟩ := (hpositive.and (hsmall.and hnear)).exists
  exact ⟨δ, hδ, hδτ, realize m (C.pulse v (a • f) δ δ),
    C.pulse_reaches m E v (a • f) hv (E.smul_mem a hf) hδ.le, hclose⟩

/-- The standard constant-force interface alone is sufficient: its zero
forcing specialization supplies the free data used for short idle arcs. -/
theorem available_projected_of_constant_force_data {ν : ℝ} (C : ConstantForceData ν)
    (m : ℕ) (E : Submodule ℝ SmoothField) (hν : 0 ≤ ν)
    (f : SmoothField) (hf : f ∈ E) :
    (reachability C.toFreeData m E).Available (projected m f) :=
  available_projected C.toFreeData C m E hν f hf

/-- For solenoidal physical actuators the available vector is their literal
Sobolev realization; arbitrary physical actuators are covered above. -/
theorem available_realize_of_solenoidal {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (C : ConstantForceData ν) (m : ℕ) (E : Submodule ℝ SmoothField)
    (hν : 0 ≤ ν) (f : SmoothField) (hf : f ∈ E)
    (hdiv : ∀ p, divergence (f : Plane → Plane) p = 0) :
    (reachability D m E).Available (realize m f) := by
  simpa only [projected, projection_realize m f hdiv] using
    available_projected D C m E hν f hf

end FlowAnalysis.DirectPhysicalAvailability
