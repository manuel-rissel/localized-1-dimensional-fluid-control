module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.AuxiliaryForce
public import FlowAnalysis.SmoothForcedEvolution

@[expose] public section

/-!
# The literal physical force for the local hydrodynamic return

The auxiliary force is built from four fixed smooth physical fields: the
compact-core velocity, its actual self transport, its actual negative
Laplacian, and the centered seed. The time coefficients are exactly the
return and injection pulse coefficients. Joint physical smoothness,
periodicity, and the original compact time support are proved.

At every Sobolev order, its actual Leray projection equals the independently
defined auxiliaryForce. The ten-direction expansion and the rescaled-force
identity are then consequences, not hypotheses. The same physical family
is used at all Sobolev orders and for the actual forced-solution reference.
-/

noncomputable section

namespace FlowAnalysis.PhysicalReturnForce

open Set RealSmoothSobolev TorusSobolev PhysicalStress Periodization
open PeriodicCoreField CoreTransportSobolev PhysicalQuadratic ViscousProfiles
open CanonicalLinearizedProjection PhysicalForcedReference ReturnClock
open AuxiliaryForce InjectedVortexPath
open TranslatedInteractions

abbrev Plane := ℝ × ℝ

def core {a : ℝ} (ha : 0 < a) (z : Plane) : SmoothField :=
  ⟨periodicCoreField a z, periodicCoreField_contDiff ha z, periodicCoreField_periodic a z⟩

def coreTransport {a : ℝ} (ha : 0 < a) (z : Plane) : SmoothField :=
  ⟨transport (core ha z) (core ha z), transport_contDiff (smooth _) (smooth _),
    transport_periodic (periodic _) (periodic _)⟩

def coreLaplacian {a : ℝ} (ha : 0 < a) (z : Plane) : SmoothField :=
  ⟨negativeLaplacian (core ha z), negativeLaplacian_contDiff (smooth _),
    negativeLaplacian_periodic (periodic _)⟩

def seed {R : ℝ} (hR : 0 < R) : SmoothField :=
  ⟨centeredVortex 1 R 0, centeredVortex_contDiff zero_lt_one hR 0,
    centeredVortex_shift 1 R 0⟩

/-- The physical auxiliary force before applying any Leray projection. -/
def physicalForce {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (ν amp δ : ℝ) (z : Plane) (t : ℝ) : SmoothField :=
  (δ ^ 2)⁻¹ • (deriv returnPulse (t / δ) • core ha z +
    (returnPulse (t / δ)) ^ 2 • coreTransport ha z) +
  δ⁻¹ • ((ν * returnPulse (t / δ)) • coreLaplacian ha z +
    (amp * injectionPulse (t / δ)) • seed hR)

theorem physicalForce_joint_smooth {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (ν amp δ : ℝ) (z : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane =>
      (physicalForce ha hR ν amp δ z q.1 : Plane → Plane) q.2) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => q.1 / δ) :=
    contDiff_fst.div_const δ
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv returnPulse) :=
    (contDiff_infty_iff_deriv.mp returnPulse_contDiff).2
  change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane =>
    (δ ^ 2)⁻¹ • (deriv returnPulse (q.1 / δ) • (core ha z : Plane → Plane) q.2 +
      (returnPulse (q.1 / δ)) ^ 2 • (coreTransport ha z : Plane → Plane) q.2) +
    δ⁻¹ • ((ν * returnPulse (q.1 / δ)) • (coreLaplacian ha z : Plane → Plane) q.2 +
      (amp * injectionPulse (q.1 / δ)) • (seed hR : Plane → Plane) q.2))
  exact (contDiff_const.fun_smul (((hd.comp ht).fun_smul ((smooth _).comp contDiff_snd)).add
    (((returnPulse_contDiff.comp ht).pow 2).fun_smul ((smooth _).comp contDiff_snd)))).add
    (contDiff_const.fun_smul (((contDiff_const.mul (returnPulse_contDiff.comp ht)).fun_smul
      ((smooth _).comp contDiff_snd)).add
      ((contDiff_const.mul (injectionPulse_contDiff.comp ht)).fun_smul
        ((smooth _).comp contDiff_snd))))

/-- A genuine jointly smooth physical forcing family, independent of m. -/
def family {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (ν amp δ : ℝ) (z : Plane) : Family where
  value t p := (physicalForce ha hR ν amp δ z t : Plane → Plane) p
  smooth := physicalForce_joint_smooth ha hR ν amp δ z
  periodic t := periodic (physicalForce ha hR ν amp δ z t)

@[simp] theorem field_family {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (ν amp δ : ℝ) (z : Plane) (t : ℝ) :
    field (family ha hR ν amp δ z) t = physicalForce ha hR ν amp δ z t := rfl

/-- Real-linear projection of the actual physical realization. -/
def projected (m : ℕ) : SmoothField →ₗ[ℝ] Sobolev (m : ℝ) :=
  ((projection (m : ℝ)).restrictScalars ℝ).toLinearMap.comp (realize m)

@[simp] theorem projected_apply (m : ℕ) (u : SmoothField) :
    projected m u = projection (m : ℝ) (realize m u) := rfl

theorem projected_core (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) :
    projected m (core ha z) = coreState m ha z :=
  PhysicalPhaseSpace.projection_realize m (core ha z) (periodicCoreField_divergence ha z)

theorem projected_coreTransport (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) :
    projected m (coreTransport ha z) = coreConvection m ha z := rfl

theorem projected_coreLaplacian (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) :
    projected m (coreLaplacian ha z) = coreViscosity m ha z :=
  projection_viscousSobolev m (periodicCoreField a z) (periodicCoreField_contDiff ha z)
    (periodicCoreField_periodic a z) (periodicCoreField_divergence ha z)

theorem projected_seed (m : ℕ) {R : ℝ} (hR : 0 < R) :
    projected m (seed hR) = centeredSobolev m hR 0 :=
  PhysicalPhaseSpace.projection_realize m (seed hR) (centeredVortex_divergence zero_lt_one hR 0)

/-- The actual physical force realizes to the already checked auxiliary
force at every order. The equality is derived from its literal formula. -/
theorem projected_realization (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (ν amp δ : ℝ) (z : Plane) (t : ℝ) :
    projection (m : ℝ) (realize m (field (family ha hR ν amp δ z) t)) =
      auxiliaryForce m ha hR ν amp δ z t := by
  rw [field_family]
  change projected m (physicalForce ha hR ν amp δ z t) = _
  rw [physicalForce]
  simp only [map_add, map_smul, projected_core, projected_coreTransport,
    projected_coreLaplacian, projected_seed]
  exact (auxiliaryForce_eq_coefficients m ha hR ν amp δ z t).symm

theorem projected_mem_extendedSpace (m : ℕ) {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1)
    (ν amp δ : ℝ) (z : Plane) (t : ℝ) :
    projection (m : ℝ) (realize m (field (family ha hR ν amp δ z) t)) ∈
      FiniteActuators.extendedSpace m ha hR := by
  rw [projected_realization]
  exact auxiliaryForce_mem_extendedSpace m ha hR hsmall ν amp δ z t

/-- This is the exact force equality required by extraction of the actual
hydrodynamic remainder; it concerns the same physical family at all orders. -/
theorem projected_at_scaled_time (m : ℕ) {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hδ : δ ≠ 0) (ν amp : ℝ) (z : Plane) (r : ℝ) :
    projection (m : ℝ) (realize m (field (family ha hR ν amp δ z) (δ * r))) =
      PhysicalScaling.scaledAuxiliaryForce m (physicalBackground a z r)
        (physicalBackground_contDiff ha z r)
        (fun p n => physicalBackground_periodic a z p r n)
        (deriv (background m ha z) r) (source m hR amp r) δ ν := by
  rw [projected_realization]
  exact auxiliaryForce_at_scaled_time m ha hR hδ ν amp z r

/-- The original physical force itself vanishes off the same compact time
window as the auxiliary coefficient formula, before any projection. -/
theorem physicalForce_eq_zero_of_notMem {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hδ : 0 < δ) (ν amp : ℝ) (z : Plane) {t : ℝ}
    (ht : t ∉ Icc (δ / 8) (7 * δ / 8)) : physicalForce ha hR ν amp δ z t = 0 := by
  have htime : t / δ ∉ Icc (1 / 8 : ℝ) (7 / 8) := by
    intro h
    apply ht
    constructor
    · have hh := (le_div_iff₀ hδ).mp h.1
      linarith
    · have hh := (div_le_iff₀ hδ).mp h.2
      linarith
  have hk : returnPulse (t / δ) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => htime (returnPulse_tsupport_subset h))
  have hb : injectionPulse (t / δ) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hh := injectionPulse_tsupport_subset h
    exact htime ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [physicalForce, hk, hb, returnPulse_deriv_eq_zero_of_notMem htime]
  simp only [zero_smul, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, smul_zero]

theorem family_eq_zero_of_notMem {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hδ : 0 < δ) (ν amp : ℝ) (z : Plane) {t : ℝ}
    (ht : t ∉ Icc (δ / 8) (7 * δ / 8)) : (family ha hR ν amp δ z).value t = 0 := by
  change (physicalForce ha hR ν amp δ z t : Plane → Plane) = 0
  rw [physicalForce_eq_zero_of_notMem ha hR hδ ν amp z ht]
  rfl

theorem physicalForce_tsupport_subset {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hδ : 0 < δ) (ν amp : ℝ) (z : Plane) :
    tsupport (physicalForce ha hR ν amp δ z) ⊆ Icc (δ / 8) (7 * δ / 8) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  exact ht (physicalForce_eq_zero_of_notMem ha hR hδ ν amp z hn)

theorem physicalForce_hasCompactSupport {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hδ : 0 < δ) (ν amp : ℝ) (z : Plane) :
    HasCompactSupport (physicalForce ha hR ν amp δ z) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (physicalForce_tsupport_subset ha hR hδ ν amp z)

theorem physicalForce_tsupport_inside_time_interval {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hδ : 0 < δ) (ν amp : ℝ) (z : Plane) :
    tsupport (physicalForce ha hR ν amp δ z) ⊆ Ioo 0 δ := by
  intro t ht
  have hh := physicalForce_tsupport_subset ha hR hδ ν amp z ht
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

/-- The actual solution reference for this literal physical forcing.
Only its standard existence/regularity data remain an explicit input. -/
def reference {ν : ℝ} (D : SmoothForcedEvolution.Data ν) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (amp δ : ℝ) (z : Plane) : Reference ν δ :=
  D.reference v hv (family ha hR ν amp δ z) δ

@[simp] theorem reference_initial {ν : ℝ} (D : SmoothForcedEvolution.Data ν)
    (v : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (amp δ : ℝ) (z : Plane) :
    (reference D v hv ha hR amp δ z).state 0 = v := D.initial v _

@[simp] theorem reference_force {ν : ℝ} (D : SmoothForcedEvolution.Data ν)
    (v : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (amp δ : ℝ) (z : Plane) :
    (reference D v hv ha hR amp δ z).force = family ha hR ν amp δ z := rfl

end FlowAnalysis.PhysicalReturnForce
