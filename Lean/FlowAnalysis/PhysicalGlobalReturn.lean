module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ConstructedLinearConnection
public import FlowAnalysis.ReturnBackgroundViscous
public import FlowAnalysis.SmoothForcedEvolution
public import FlowAnalysis.PhysicalHydrodynamicConvergence

@[expose] public section

/-!
# An actual localized nonlinear return for arbitrary equal-mean endpoints

The prescribed physical force is the rescaled sum of the constructed
localized Euler force, localized viscous force, and localized linear
connection force. The same jointly smooth periodic physical family is
used in every Sobolev order. Its actual projected rescaling identity is
proved from the background Euler equation and the Laplacian projection.

The linearized path, genuine temporal derivatives, solenoidality and
endpoints come from the already constructed characteristic connection.
A fixed spatial derivative bound follows from joint smoothness on a
compact time interval and a compact fundamental cell. The physical
hydrodynamic theorem then proves convergence of the actual forced
solution endpoints, assuming the standard smooth forced-evolution interface.

This module does not claim that the endpoint-dependent connection forces
belong to one finite-dimensional actuator space.
-/

noncomputable section

namespace FlowAnalysis.PhysicalGlobalReturn

open Set Filter RealSmoothSobolev TorusSobolev PhysicalStress Periodization
open CanonicalLinearizedProjection LinearizedProjectionEvolution PhysicalForcedReference
open CoreTransportSobolev PhysicalQuadratic PhysicalScaling ConstructedLinearConnection
open LocalTorusForcing TorusFourier TorusSmooth SobolevLens ActuatorMean
open scoped Topology

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

def endpointField (v : Endpoint) : SmoothField := ⟨v.value, v.smooth, v.periodic⟩

def returnBackground (d : Geometry ω) (t : ℝ) : SmoothField :=
  field (background d) t

def linearState (d : Geometry ω) (v₀ v₁ : Endpoint) (t : ℝ) : SmoothField :=
  field (connectedState d v₀ v₁) t

def eulerFamily (d : Geometry ω) : Family where
  value := ReturnBackgroundEuler.force d.schedule
  smooth := ReturnBackgroundEuler.force_smooth d.schedule
  periodic := ReturnBackgroundEuler.force_periodic d.schedule

def viscousFamily (d : Geometry ω) : Family where
  value := ReturnBackgroundViscous.field d.schedule
  smooth := ReturnBackgroundViscous.field_joint_smooth d.schedule
  periodic := ReturnBackgroundViscous.field_periodic d.schedule

/-- The literal physical force, before applying the Leray projection. -/
def physicalForce (d : Geometry ω) (v₀ v₁ : Endpoint) (ν δ t : ℝ) : SmoothField :=
  (δ⁻¹) ^ 2 • field (eulerFamily d) (t / δ) +
    δ⁻¹ • (ν • field (viscousFamily d) (t / δ) +
      field (localizedForce d v₀ v₁) (t / δ))

private theorem rescaled_sum_contDiff (E V F : Family) (ν δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane =>
      (δ⁻¹) ^ 2 • E.value (q.1 / δ) q.2 +
        δ⁻¹ • (ν • V.value (q.1 / δ) q.2 + F.value (q.1 / δ) q.2)) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => (q.1 / δ, q.2)) :=
    (contDiff_fst.div_const δ).prodMk contDiff_snd
  exact (contDiff_const.fun_smul (E.smooth.comp ht)).add
    (contDiff_const.fun_smul ((contDiff_const.fun_smul (V.smooth.comp ht)).add (F.smooth.comp ht)))

theorem physicalForce_joint_smooth (d : Geometry ω) (v₀ v₁ : Endpoint) (ν δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane =>
      (physicalForce d v₀ v₁ ν δ q.1 : Plane → Plane) q.2) :=
  rescaled_sum_contDiff (eulerFamily d) (viscousFamily d) (localizedForce d v₀ v₁) ν δ

def family (d : Geometry ω) (v₀ v₁ : Endpoint) (ν δ : ℝ) : Family where
  value t p := (physicalForce d v₀ v₁ ν δ t : Plane → Plane) p
  smooth := physicalForce_joint_smooth d v₀ v₁ ν δ
  periodic t := periodic (physicalForce d v₀ v₁ ν δ t)

@[simp] theorem field_family (d : Geometry ω) (v₀ v₁ : Endpoint) (ν δ t : ℝ) :
    field (family d v₀ v₁ ν δ) t = physicalForce d v₀ v₁ ν δ t := rfl

def backgroundDerivative (d : Geometry ω) (m : ℕ) (t : ℝ) : Sobolev (m : ℝ) :=
  projection (m : ℝ) (realize m (field (eulerFamily d) t)) -
    selfConvection m (returnBackground d t) (smooth _) (periodic _)

def linearSource (d : Geometry ω) (v₀ v₁ : Endpoint) (m : ℕ) (t : ℝ) :
    Sobolev (m : ℝ) :=
  projection (m : ℝ) (realize m (field (localizedForce d v₀ v₁) t))

def linearDerivative (d : Geometry ω) (v₀ v₁ : Endpoint) (m : ℕ) (t : ℝ) :
    Sobolev (m : ℝ) :=
  linearSource d v₀ v₁ m t - projectedMixed m (returnBackground d t)
    (linearState d v₀ v₁ t) (smooth _) (smooth _) (periodic _) (periodic _)

theorem background_hasDerivAt (d : Geometry ω) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun r => realize m (returnBackground d r)) (backgroundDerivative d m t) t :=
  ReturnBackgroundEuler.velocity_hasDerivAt d.schedule m t

theorem linearState_hasDerivAt (d : Geometry ω) (v₀ v₁ : Endpoint) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun r => realize m (linearState d v₀ v₁ r))
      (linearDerivative d v₀ v₁ m t) t :=
  hasDerivAt_full_projected_equation d v₀ v₁ m t

theorem linearState_equation (d : Geometry ω) (v₀ v₁ : Endpoint) (m : ℕ) (t : ℝ) :
    linearDerivative d v₀ v₁ m t + projectedMixed m (returnBackground d t)
      (linearState d v₀ v₁ t) (smooth _) (smooth _) (periodic _) (periodic _) =
        linearSource d v₀ v₁ m t := sub_add_cancel _ _

theorem returnBackground_divergence (d : Geometry ω) (t : ℝ) (p : Plane) :
    divergence (returnBackground d t : Plane → Plane) p = 0 :=
  background_divergence d t p

theorem linearState_divergence (d : Geometry ω) (v₀ v₁ : Endpoint) (t : ℝ) (p : Plane) :
    divergence (linearState d v₀ v₁ t : Plane → Plane) p = 0 :=
  connectedState_divergence d v₀ v₁ t p

theorem returnBackground_zero (d : Geometry ω) : returnBackground d 0 = 0 := by
  apply Subtype.ext
  change ReturnCharacteristicData.U d.schedule 0 = 0
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hh := ReturnCharacteristicData.U_tsupport_subset d.schedule h
  exact (lt_irrefl (0 : ℝ)) hh.1

theorem returnBackground_one (d : Geometry ω) : returnBackground d 1 = 0 := by
  apply Subtype.ext
  change ReturnCharacteristicData.U d.schedule 1 = 0
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hh := ReturnCharacteristicData.U_tsupport_subset d.schedule h
  exact (lt_irrefl (1 : ℝ)) hh.2

theorem linearState_initial (d : Geometry ω) (v₀ v₁ : Endpoint) :
    linearState d v₀ v₁ 0 = endpointField v₀ :=
  Subtype.ext (connectedState_initial d v₀ v₁)

theorem linearState_terminal (d : Geometry ω) (v₀ v₁ : Endpoint)
    (hm : PhysicalMean.physicalMean v₁.value = PhysicalMean.physicalMean v₀.value) :
    linearState d v₀ v₁ 1 = endpointField v₁ :=
  Subtype.ext (connectedState_final d v₀ v₁ hm)

theorem linearSource_contDiff (d : Geometry ω) (v₀ v₁ : Endpoint) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (linearSource d v₀ v₁ m) :=
  projected_contDiff (localizedForce d v₀ v₁) m

/-- The compact spacetime bound controls the actual spatial derivative
supremum used by the energy estimate, uniformly throughout the return. -/
theorem exists_background_derivative_bound (d : Geometry ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      PhysicalEnergy.derivativeBound (returnBackground d t : Plane → Plane) ≤ K := by
  have hc : IsCompact ((Icc (0 : ℝ) 1) ×ˢ PhysicalEnergy.unitCell) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn
    (ReturnCharacteristicData.matrix_contDiff d.schedule).continuous.continuousOn
  refine ⟨max 0 K, le_max_left _ _, fun t ht => ?_⟩
  apply csSup_le
  · exact ⟨_, 0, by simp [PhysicalEnergy.unitCell, Prod.le_def], rfl⟩
  · rintro y ⟨p, hp, rfl⟩
    change ‖fderiv ℝ (ReturnCharacteristicData.U d.schedule t) p‖ ≤ max 0 K
    rw [← ReturnCharacteristicData.matrix_eq_fderiv]
    exact (hK (t, p) ⟨ht, hp⟩).trans (le_max_right _ _)

/-- The independently constructed physical force has precisely the
auxiliary rescaling required by the genuine nonlinear remainder. -/
theorem projected_at_scaled_time (d : Geometry ω) (v₀ v₁ : Endpoint) (m : ℕ)
    (ν δ t : ℝ) (hδ : δ ≠ 0) :
    projection (m : ℝ) (realize m (field (family d v₀ v₁ ν δ) (δ * t))) =
      scaledAuxiliaryForce m (returnBackground d t) (smooth _) (periodic _)
        (backgroundDerivative d m t) (linearSource d v₀ v₁ m t) δ ν := by
  rw [field_family]
  let P : SmoothField →ₗ[ℝ] Sobolev (m : ℝ) :=
    ((projection (m : ℝ)).restrictScalars ℝ).toLinearMap.comp (realize m)
  change P (physicalForce d v₀ v₁ ν δ (δ * t)) = _
  have ht : δ * t / δ = t := by field_simp
  rw [physicalForce, ht]
  simp only [map_add, map_smul]
  have hv : P (field (viscousFamily d) t) =
      ViscousProfiles.viscousSobolev m (returnBackground d t) (smooth _) (periodic _) :=
    ReturnBackgroundViscous.projection_realization d.schedule m t
  rw [hv]
  unfold scaledAuxiliaryForce backgroundDerivative linearSource
  rw [sub_add_cancel]
  rfl

/-- Every physical force slice has the same compact spatial support,
independently of the endpoints and the rescaling parameter. -/
theorem family_spatial_tsupport (d : Geometry ω) (v₀ v₁ : Endpoint) (ν δ t : ℝ) :
    tsupport ((family d v₀ v₁ ν δ).value t) ⊆
      toTorus ⁻¹' spatialRegion d := by
  apply closure_minimal _ ((spatialRegion_compact d).isClosed.preimage toTorus_continuous)
  intro p hp
  by_contra hn
  have he : ReturnBackgroundEuler.force d.schedule (t / δ) p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h =>
      hn (Or.inr (ReturnBackgroundEuler.force_tsupport d.schedule (t / δ) h)))
  have hv : ReturnBackgroundViscous.field d.schedule (t / δ) p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h =>
      hn (Or.inr (ReturnBackgroundViscous.field_tsupport d.schedule (t / δ) h)))
  have hl : (localizedForce d v₀ v₁).value (t / δ) p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h =>
      hn (localizedForce_spatial_tsupport d v₀ v₁ (t / δ) h))
  apply hp
  change (δ⁻¹) ^ 2 • ReturnBackgroundEuler.force d.schedule (t / δ) p +
    δ⁻¹ • (ν • ReturnBackgroundViscous.field d.schedule (t / δ) p +
      (localizedForce d v₀ v₁).value (t / δ) p) = 0
  rw [he, hv, hl]
  simp only [smul_zero, add_zero]

/-- Localization of the genuine real quotient representative, in the
form used by physical periodic local universality. -/
theorem family_quotient_tsupport_region (d : Geometry ω) (v₀ v₁ : Endpoint) (ν δ t : ℝ) :
    tsupport (PhysicalMean.quotient (field (family d v₀ v₁ ν δ) t)
      (smooth _) (periodic _)) ⊆ spatialRegion d := by
  apply closure_minimal _ (spatialRegion_compact d).isClosed
  intro q hq
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  have hp : (family d v₀ v₁ ν δ).value t p ≠ 0 := hq
  exact family_spatial_tsupport d v₀ v₁ ν δ t (subset_tsupport _ hp)

theorem family_quotient_tsupport (d : Geometry ω) (v₀ v₁ : Endpoint) (ν δ t : ℝ) :
    tsupport (PhysicalMean.quotient (field (family d v₀ v₁ ν δ) t)
      (smooth _) (periodic _)) ⊆ ω :=
  (family_quotient_tsupport_region d v₀ v₁ ν δ t).trans (spatialRegion_subset d)

/-- The physical force has zero actual mean before projection, at every
Sobolev order and for every rescaling parameter. -/
theorem family_mean_zero (d : Geometry ω) (v₀ v₁ : Endpoint) (ν δ : ℝ) (m : ℕ) (t : ℝ) :
    mean (realize m (field (family d v₀ v₁ ν δ) t)).1 = 0 := by
  rw [field_family]
  change meanLinear (m : ℝ) (realize m (physicalForce d v₀ v₁ ν δ t)) = 0
  rw [physicalForce]
  simp only [map_add, map_smul]
  change (δ⁻¹) ^ 2 • mean (ReturnBackgroundEuler.forceSobolev d.schedule m (t / δ)).1 +
    δ⁻¹ • (ν • mean (ReturnBackgroundViscous.realization d.schedule m (t / δ)).1 +
      mean (realization (localizedForce d v₀ v₁) m (t / δ)).1) = 0
  rw [ReturnBackgroundEuler.force_mean_zero, ReturnBackgroundViscous.field_mean_zero,
    localizedForce_mean_zero]
  simp only [smul_zero, add_zero]

theorem family_physicalMean_zero (d : Geometry ω) (v₀ v₁ : Endpoint) (ν δ t : ℝ) :
    PhysicalMean.physicalMean (field (family d v₀ v₁ ν δ) t : Plane → Plane) = 0 :=
  (PhysicalMean.physicalMean_zero_iff 0 _ (smooth _) (periodic _)).mpr
    (family_mean_zero d v₀ v₁ ν δ 0 t)

/-- The actual forced solution for the literal localized family. No
stability or singular-limit property is included in the existence input. -/
def reference {ν : ℝ} (D : SmoothForcedEvolution.Data ν)
    (d : Geometry ω) (v₀ v₁ : Endpoint) (δ : ℝ) : Reference ν δ :=
  D.reference (endpointField v₀) v₀.solenoidal (family d v₀ v₁ ν δ) δ

@[simp] theorem reference_initial {ν : ℝ} (D : SmoothForcedEvolution.Data ν)
    (d : Geometry ω) (v₀ v₁ : Endpoint) (δ : ℝ) :
    (reference D d v₀ v₁ δ).state 0 = endpointField v₀ := D.initial _ _

@[simp] theorem reference_force {ν : ℝ} (D : SmoothForcedEvolution.Data ν)
    (d : Geometry ω) (v₀ v₁ : Endpoint) (δ : ℝ) :
    (reference D d v₀ v₁ δ).force = family d v₀ v₁ ν δ := rfl

/-- The nonlinear remainder extracted from the actual physical solution
converges to the independently constructed global linear connection. -/
theorem remainder_tendstoUniformlyOn {ν : ℝ} (D : SmoothForcedEvolution.Data ν)
    (d : Geometry ω) (v₀ v₁ : Endpoint) (m : ℕ) (hm : 2 ≤ m) (hν : 0 ≤ ν) :
    TendstoUniformlyOn
      (fun δ t => realize m (PhysicalHydrodynamicRemainder.remainder (returnBackground d)
        (reference D d v₀ v₁ δ).state δ t))
      (fun t => realize m (linearState d v₀ v₁ t)) (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
  apply PhysicalHydrodynamicConvergence.remainder_tendstoUniformlyOn m hm hν
    (returnBackground d) (linearState d v₀ v₁) (backgroundDerivative d)
    (linearDerivative d v₀ v₁) (linearSource d v₀ v₁) (reference D d v₀ v₁)
  · exact fun t _ p => returnBackground_divergence d t p
  · exact fun t _ p => linearState_divergence d v₀ v₁ t p
  · exact fun n t _ => background_hasDerivAt d n t
  · exact fun n t _ => linearState_hasDerivAt d v₀ v₁ n t
  · exact returnBackground_zero d
  · intro δ _
    rw [reference_initial, linearState_initial]
  · intro n δ hδ t _
    exact projected_at_scaled_time d v₀ v₁ n ν δ t hδ.ne'
  · exact fun n t _ => linearState_equation d v₀ v₁ n t
  · exact fun n => (linearSource_contDiff d v₀ v₁ n).continuous.continuousOn
  · obtain ⟨K, hK, hbound⟩ := exists_background_derivative_bound d
    exact ⟨K, hK, fun t ht => hbound t ⟨ht.1, ht.2.le⟩⟩

/-- For equal actual physical means, the actual controlled endpoint tends
to the prescribed target in every natural Sobolev order at least two. -/
theorem endpoint_tendsto {ν : ℝ} (D : SmoothForcedEvolution.Data ν)
    (d : Geometry ω) (v₀ v₁ : Endpoint)
    (hmean : PhysicalMean.physicalMean v₁.value = PhysicalMean.physicalMean v₀.value)
    (m : ℕ) (hm : 2 ≤ m) (hν : 0 ≤ ν) :
    Tendsto (fun δ => realize m ((reference D d v₀ v₁ δ).state δ))
      (𝓝[>] 0) (𝓝 (realize m (endpointField v₁))) := by
  have h := (remainder_tendstoUniformlyOn D d v₀ v₁ m hm hν).tendsto_at
    (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  simpa only [PhysicalHydrodynamicRemainder.remainder_terminal (returnBackground d) _ _
    (returnBackground_one d), linearState_terminal d v₀ v₁ hmean] using h

end FlowAnalysis.PhysicalGlobalReturn
