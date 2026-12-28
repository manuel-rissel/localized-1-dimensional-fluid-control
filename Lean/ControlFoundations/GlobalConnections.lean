module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalGlobalReturn
public import FlowAnalysis.PhysicalReferenceLimits
public import FlowAnalysis.PhysicalAffineReference
public import FlowAnalysis.ConstructedSmoothEvolution
public import FlowAnalysis.CanonicalFreeEndpoint

/-!
# Global control from local projected forces

The global return and the physical Navier--Stokes estimates are independent
of the particular finite family of control profiles. The sole local control
premise in this module is availability of the Leray projections of smooth
mean-zero forces supported in a fixed nonempty open set.

This implication uses the constructed return trajectory. It is an alternative
to propagation of an annihilating distribution by the adjoint linearized Euler
equation. Both lead from local control directions to global ones, but only the
former construction is used in these proofs.

The conclusions below concern smooth initial and terminal velocities, no
additional prescribed force, and bounded measurable control coefficients.
Parameter-uniform control, smooth coefficients, rough prescribed forces and
exact finite-dimensional observations require further results.
-/

@[expose] public section
noncomputable section

namespace ControlFoundations.GlobalConnections

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalStress
open PhysicalForcedReference PhysicalControlReachability
open LocalTorusForcing TorusFourier

abbrev Plane := ℝ × ℝ

/-- The local premise refers to actual smooth physical forces before
projection, and to actual controlled Navier--Stokes arcs after projection. -/
def LocalForcingAvailable {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (E : Submodule ℝ SmoothField) (ω : Set Torus) : Prop :=
  ∀ f : SmoothField,
    tsupport (PhysicalMean.quotient f (smooth f) (periodic f)) ⊆ ω →
    PhysicalMean.physicalMean (f : Plane → Plane) = 0 →
    (reachability D m E).Available (projection (m : ℝ) (realize m f))

def endpoint (v : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    ConstructedLinearConnection.Endpoint := ⟨v, smooth v, periodic v, hv⟩

@[simp] theorem endpointField_endpoint (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    PhysicalGlobalReturn.endpointField (endpoint v hv) = v := rfl

/-- Local projected-force availability suffices for an arbitrarily short
connection between smooth solenoidal velocities with the same mean. -/
theorem rapid_same_mean {ν : ℝ}
    (D : SmoothFreeEvolution.Data ν) (F : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν) (E : Submodule ℝ SmoothField)
    {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hlocal : LocalForcingAvailable D m E ω)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (v₀ v₁ : SmoothField)
    (h₀ : ∀ p, divergence (v₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (v₁ : Plane → Plane) p = 0)
    (hmean : PhysicalMean.physicalMean (v₁ : Plane → Plane) =
      PhysicalMean.physicalMean (v₀ : Plane → Plane))
    (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ T : ℝ, 0 < T ∧ T < τ ∧ ∃ y : Sobolev (m : ℝ),
      Reaches m ν E T (realize m v₀) y ∧ ‖y - realize m v₁‖ < ε := by
  let d := ConstructedLinearConnection.geometryOfOpen hω hne
  let u₀ := endpoint v₀ h₀
  let u₁ := endpoint v₁ h₁
  let refs := PhysicalGlobalReturn.reference F d u₀ u₁
  apply PhysicalReferenceLimits.rapid_replacement D m hm hν E Φ hΦ hcontinuous
    hjoint refs v₀ (realize m v₁)
  · intro δ _
    exact PhysicalGlobalReturn.reference_initial F d u₀ u₁ δ
  · exact PhysicalGlobalReturn.endpoint_tendsto F d u₀ u₁ hmean m (by omega) hν
  · intro δ _ t _
    exact hlocal (field (refs δ).force t)
      (PhysicalGlobalReturn.family_quotient_tsupport d u₀ u₁ ν δ t)
      (PhysicalGlobalReturn.family_physicalMean_zero d u₀ u₁ ν δ t)
  · exact hε
  · exact hτ

/-- The same rapid connection in the Sobolev phase space. -/
theorem rapid_connection {ν : ℝ}
    (D : SmoothFreeEvolution.Data ν) (F : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν) (E : Submodule ℝ SmoothField)
    {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hlocal : LocalForcingAvailable D m E ω)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (x y : Sobolev (m : ℝ))
    (hx : x ∈ PhysicalPhaseSpace.smoothStates m)
    (hy : y ∈ PhysicalPhaseSpace.smoothStates m)
    (hmean : PhysicalControlMomentum.momentum m x = PhysicalControlMomentum.momentum m y)
    (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ T : ℝ, 0 < T ∧ T < τ ∧ ∃ z : Sobolev (m : ℝ),
      (reachability D m E).reaches T x z ∧ ‖z - y‖ < ε := by
  obtain ⟨v₀, h₀, rfl⟩ := hx
  obtain ⟨v₁, h₁, rfl⟩ := hy
  exact rapid_same_mean D F m hm hν E hω hne hlocal Φ hΦ hcontinuous hjoint
    v₀ v₁ h₀ h₁ (PhysicalControlMomentum.physicalMean_eq_of_momentum_eq
      m v₁ v₀ hmean.symm) ε τ hε hτ

/-- Every smooth global solenoidal mean-zero field is an available increment. -/
theorem available_smooth_zero_mean {ν : ℝ}
    (D : SmoothFreeEvolution.Data ν) (F : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν) (E : Submodule ℝ SmoothField)
    {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hlocal : LocalForcingAvailable D m E ω)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (h : SmoothField) (hd : ∀ p, divergence (h : Plane → Plane) p = 0)
    (hz : PhysicalMean.physicalMean (h : Plane → Plane) = 0) :
    (reachability D m E).Available (realize m h) := by
  apply (reachability D m E).available_of_rapid_connection
    (PhysicalControlMomentum.momentum m).toLinearMap
  · intro x hx y hy hxy ε hε τ hτ
    exact rapid_connection D F m hm hν E hω hne hlocal Φ hΦ hcontinuous hjoint
      x y hx hy hxy ε τ hε hτ
  · exact PhysicalPhaseSpace.realize_mem_smoothStates m h hd
  · exact (PhysicalControlMomentum.momentum_realize_zero_iff m h).mpr hz

/-- The prescribed positive terminal time is obtained by replacing the
force of an affine reference curve between the two smooth velocities. -/
theorem exact_time_same_mean {ν : ℝ}
    (D : SmoothFreeEvolution.Data ν) (F : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν) (E : Submodule ℝ SmoothField)
    {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hlocal : LocalForcingAvailable D m E ω)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (v₀ v₁ : SmoothField)
    (h₀ : ∀ p, divergence (v₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (v₁ : Plane → Plane) p = 0)
    (hmean : PhysicalMean.physicalMean (v₁ : Plane → Plane) =
      PhysicalMean.physicalMean (v₀ : Plane → Plane))
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      Reaches m ν E T (realize m v₀) y ∧ ‖y - realize m v₁‖ < ε := by
  let ref := PhysicalAffineReference.reference ν T v₀ v₁ h₀ h₁
  have hf : ∀ t ∈ Icc (0 : ℝ) T,
      (reachability D m E).Available
        (projection (m : ℝ) (realize m (field ref.force t))) := by
    intro t _
    obtain ⟨w, hwd, hwz, hwe⟩ :=
      PhysicalAffineReference.exists_projected_force ν T v₀ v₁ h₀ h₁ hmean t
    rw [← hwe m]
    exact available_smooth_zero_mean D F m hm hν E hω hne hlocal Φ hΦ
      hcontinuous hjoint w hwd hwz
  obtain ⟨y, hr, he⟩ := PhysicalEndpointReplacement.exact_time_replacement
    D m hm hν E ref hT Φ hΦ hcontinuous
    (hjoint _ (ref.state_mem_smoothStates m ⟨hT.le, le_rfl⟩)) hf ε hε
  have hi : ref.state 0 = v₀ := PhysicalAffineReference.reference_initial ν T v₀ v₁ h₀ h₁
  have ht : ref.state T = v₁ := PhysicalAffineReference.reference_terminal ν T v₀ v₁ h₀ h₁ hT.ne'
  rw [hi] at hr
  rw [ht] at he
  exact ⟨y, hr, he⟩

/-- A fixed finite actuator family yields literal scalar coefficients
and a physical trajectory on the prescribed interval. -/
theorem exact_time_controls {ν : ℝ} {N : ℕ}
    (D : SmoothFreeEvolution.Data ν) (F : SmoothForcedEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν) (g : Fin N → SmoothField)
    {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hlocal : LocalForcingAvailable D m (PhysicalActuatorCoefficients.physicalSpan g) ω)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 ≤ t → Continuous (Φ t))
    (hjoint : ∀ x ∈ PhysicalPhaseSpace.smoothStates m,
      ContinuousAt (fun p : ℝ × Sobolev (m : ℝ) => Φ p.1 p.2) (0, x))
    (v₀ v₁ : SmoothField)
    (h₀ : ∀ p, divergence (v₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (v₁ : Plane → Plane) p = 0)
    (hmean : PhysicalMean.physicalMean (v₁ : Plane → Plane) =
      PhysicalMean.physicalMean (v₀ : Plane → Plane))
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      ∃ w : PhysicalControlWords.Trajectory m ν
        (PhysicalActuatorCoefficients.physicalSpan g) T (realize m v₀) y,
      ∃ c : ℝ → Fin N → ℝ,
        PhysicalActuatorCoefficients.IsAdmissible T w.switches c ∧
        (∀ t, w.force t = ∑ i, c t i • g i) ∧ ‖y - realize m v₁‖ < ε := by
  obtain ⟨y, hr, he⟩ := exact_time_same_mean D F m hm hν
    (PhysicalActuatorCoefficients.physicalSpan g) hω hne hlocal Φ hΦ
    hcontinuous hjoint v₀ v₁ h₀ h₁ hmean T ε hT hε
  obtain ⟨w, c, hc, hrec⟩ := PhysicalActuatorCoefficients.reaches_exists_trajectory_coefficients
    m g hr (PhysicalPhaseSpace.realize_mem_smoothStates m v₀ h₀)
  exact ⟨y, w, c, hc, hrec, he⟩

/-- All ordinary Navier--Stokes evolution inputs in the preceding theorem
are supplied by the existing Galerkin construction. Only the stated local
control property remains a hypothesis. -/
theorem exact_time_controls_of_local {ν : ℝ} (hν : 0 < ν) {N : ℕ}
    (m : ℕ) (hm : 4 ≤ m) (g : Fin N → SmoothField)
    {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hlocal : LocalForcingAvailable (ConstructedSmoothEvolution.freeData ν hν)
      m (PhysicalActuatorCoefficients.physicalSpan g) ω)
    (v₀ v₁ : SmoothField)
    (h₀ : ∀ p, divergence (v₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (v₁ : Plane → Plane) p = 0)
    (hmean : PhysicalMean.physicalMean (v₁ : Plane → Plane) =
      PhysicalMean.physicalMean (v₀ : Plane → Plane))
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ y : Sobolev (m : ℝ),
      ∃ w : PhysicalControlWords.Trajectory m ν
        (PhysicalActuatorCoefficients.physicalSpan g) T (realize m v₀) y,
      ∃ c : ℝ → Fin N → ℝ,
        PhysicalActuatorCoefficients.IsAdmissible T w.switches c ∧
        (∀ t, w.force t = ∑ i, c t i • g i) ∧ ‖y - realize m v₁‖ < ε := by
  let D := ConstructedSmoothEvolution.freeData ν hν
  let Ψ := CanonicalFreeEndpoint.endpoint hν D m
  obtain ⟨hΦ,hc,hj⟩ := PhysicalEndpointExtension.extension_conditions D m Ψ
    (CanonicalFreeEndpoint.endpoint_compatible hν D m)
    (CanonicalFreeEndpoint.endpoint_continuous hν D m)
    (CanonicalFreeEndpoint.endpoint_joint_zero hν D m hm)
  exact exact_time_controls D (ConstructedSmoothEvolution.smoothForce ν hν)
    m hm hν.le g hω hne hlocal (PhysicalEndpointExtension.extend (m : ℝ) Ψ)
    hΦ hc hj v₀ v₁ h₀ h₁ hmean T ε hT hε

end ControlFoundations.GlobalConnections
