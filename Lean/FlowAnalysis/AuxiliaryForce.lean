module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FiniteActuators
public import FlowAnalysis.InjectedVortexPath
public import FlowAnalysis.CoreProfileExpansion
public import FlowAnalysis.PhysicalScaling

@[expose] public section

/-!
# The actual rescaled auxiliary force

The force is defined using the actual H^m time derivative, actual projected
physical self convection, and actual negative Laplacian of the return
background. Its coefficient formula is proved from those definitions.
For each positive time scale it is a smooth compactly time-supported H^m
curve, with support strictly inside the time interval (0,delta).

These are forcing identities, not existence or approximation statements
about a nonlinear Navier--Stokes solution driven by this force.
-/

noncomputable section

namespace FlowAnalysis.AuxiliaryForce

open Set Periodization TorusSobolev CoreTransportSobolev PeriodicCoreField
open ReturnClock InjectedVortexPath ViscousProfiles PhysicalQuadratic FiniteActuators
open LargePeriodicStationarity CoreProfileExpansion
open scoped Topology

abbrev Plane := ℝ × ℝ

def coreState (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) : Sobolev (m : ℝ) :=
  planarSobolev m (periodicCoreField a z) (periodicCoreField_contDiff ha z)
    (periodicCoreField_periodic a z)

def coreViscosity (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) : Sobolev (m : ℝ) :=
  viscousSobolev m (periodicCoreField a z) (periodicCoreField_contDiff ha z)
    (periodicCoreField_periodic a z)

def coreConvection (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) : Sobolev (m : ℝ) :=
  selfConvection m (periodicCoreField a z) (periodicCoreField_contDiff ha z)
    (periodicCoreField_periodic a z)

def background (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) : Sobolev (m : ℝ) :=
  returnPulse t • coreState m ha z

theorem background_eq_physical (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) :
    background m ha z t = planarSobolev m (physicalBackground a z t)
      (physicalBackground_contDiff ha z t)
      (fun p n => physicalBackground_periodic a z p t n) :=
  (planarSobolev_smul m _ _ _ (returnPulse t)).symm

theorem background_hasDerivAt (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) :
    HasDerivAt (background m ha z) (deriv returnPulse t • coreState m ha z) t :=
  ((returnPulse_contDiff.differentiable (by simp) t).hasDerivAt).smul_const _

theorem background_deriv (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) :
    deriv (background m ha z) t = deriv returnPulse t • coreState m ha z :=
  (background_hasDerivAt m ha z t).deriv

theorem background_zero (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) :
    background m ha z 0 = 0 := by
  rw [background, returnPulse_eq_zero_left (by norm_num), zero_smul]

theorem background_one (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) :
    background m ha z 1 = 0 := by
  rw [background, returnPulse_eq_zero_right (by norm_num), zero_smul]

/-- This definition uses the actual time derivative and physical differential
operators. The coefficient expansion below is a theorem. -/
def auxiliaryForce (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (ν amp δ : ℝ) (z : Plane) (t : ℝ) : Sobolev (m : ℝ) :=
  (δ ^ 2)⁻¹ • (deriv (background m ha z) (t / δ) +
    selfConvection m (physicalBackground a z (t / δ))
      (physicalBackground_contDiff ha z (t / δ))
      (fun p n => physicalBackground_periodic a z p (t / δ) n)) +
  δ⁻¹ • (ν • viscousSobolev m (physicalBackground a z (t / δ))
      (physicalBackground_contDiff ha z (t / δ))
      (fun p n => physicalBackground_periodic a z p (t / δ) n) +
    source m hR amp (t / δ))

theorem auxiliaryForce_eq_coefficients (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (ν amp δ : ℝ) (z : Plane) (t : ℝ) :
    auxiliaryForce m ha hR ν amp δ z t =
      (δ ^ 2)⁻¹ • (deriv returnPulse (t / δ) • coreState m ha z +
        (returnPulse (t / δ)) ^ 2 • coreConvection m ha z) +
      δ⁻¹ • ((ν * returnPulse (t / δ)) • coreViscosity m ha z +
        (amp * injectionPulse (t / δ)) • centeredSobolev m hR 0) := by
  unfold auxiliaryForce physicalBackground
  rw [background_deriv, selfConvection_smul, viscousSobolev_smul, smul_smul]
  rfl

theorem auxiliaryForce_contDiff (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (ν amp δ : ℝ) (z : Plane) : ContDiff ℝ (⊤ : ℕ∞) (auxiliaryForce m ha hR ν amp δ z) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t / δ) := contDiff_id.div_const δ
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv returnPulse) :=
    (contDiff_infty_iff_deriv.mp returnPulse_contDiff).2
  rw [show auxiliaryForce m ha hR ν amp δ z = fun t =>
      (δ ^ 2)⁻¹ • (deriv returnPulse (t / δ) • coreState m ha z +
        (returnPulse (t / δ)) ^ 2 • coreConvection m ha z) +
      δ⁻¹ • ((ν * returnPulse (t / δ)) • coreViscosity m ha z +
        (amp * injectionPulse (t / δ)) • centeredSobolev m hR 0) from
    funext (auxiliaryForce_eq_coefficients m ha hR ν amp δ z)]
  exact (contDiff_const.fun_smul (((hd.comp ht).smul contDiff_const).add
    (((returnPulse_contDiff.comp ht).pow 2).smul contDiff_const))).add
    (contDiff_const.fun_smul (((contDiff_const.mul (returnPulse_contDiff.comp ht)).smul
      contDiff_const).add ((contDiff_const.mul (injectionPulse_contDiff.comp ht)).smul
      contDiff_const)))

theorem returnPulse_deriv_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Icc (1 / 8 : ℝ) (7 / 8)) :
    deriv returnPulse t = 0 := by
  have hf : fderiv ℝ returnPulse t = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => ht (returnPulse_tsupport_subset (tsupport_fderiv_subset ℝ h)))
  change fderiv ℝ returnPulse t 1 = 0
  rw [hf]
  rfl

theorem auxiliaryForce_eq_zero_of_notMem (m : ℕ) {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hδ : 0 < δ) (ν amp : ℝ) (z : Plane) {t : ℝ}
    (ht : t ∉ Icc (δ / 8) (7 * δ / 8)) : auxiliaryForce m ha hR ν amp δ z t = 0 := by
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
  rw [auxiliaryForce_eq_coefficients, hk, hb, returnPulse_deriv_eq_zero_of_notMem htime]
  simp only [zero_smul, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, smul_zero]

theorem auxiliaryForce_tsupport_subset (m : ℕ) {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hδ : 0 < δ) (ν amp : ℝ) (z : Plane) :
    tsupport (auxiliaryForce m ha hR ν amp δ z) ⊆ Icc (δ / 8) (7 * δ / 8) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  exact ht (auxiliaryForce_eq_zero_of_notMem m ha hR hδ ν amp z hn)

theorem auxiliaryForce_hasCompactSupport (m : ℕ) {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hδ : 0 < δ) (ν amp : ℝ) (z : Plane) :
    HasCompactSupport (auxiliaryForce m ha hR ν amp δ z) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (auxiliaryForce_tsupport_subset m ha hR hδ ν amp z)

theorem auxiliaryForce_tsupport_inside_time_interval (m : ℕ) {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hδ : 0 < δ) (ν amp : ℝ) (z : Plane) :
    tsupport (auxiliaryForce m ha hR ν amp δ z) ⊆ Ioo 0 δ := by
  intro t ht
  have hh := auxiliaryForce_tsupport_subset m ha hR hδ ν amp z ht
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem coreState_eq_profiles (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (z : Plane) :
    coreState m ha z =
      ((z.2 - z.1) / a) • profile m ha hR 0 +
      (-z.2 / a) • profile m ha hR 1 + (z.1 / a) • profile m ha hR 2 :=
  coreSobolev_eq_combination3 m ha z

theorem coreViscosity_eq_profiles (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (z : Plane) :
    coreViscosity m ha z =
      ((z.2 - z.1) / a) • profile m ha hR 3 +
      (-z.2 / a) • profile m ha hR 4 + (z.1 / a) • profile m ha hR 5 := by
  unfold coreViscosity
  rw [viscousSobolev_congr m _ _ _
    (combination3_contDiff (periodicLarge_contDiff ha 0)
      (periodicLarge_contDiff ha (a, 0)) (periodicLarge_contDiff ha (0, a))
      ((z.2 - z.1) / a) (-z.2 / a) (z.1 / a)) _
    (combination3_periodic (periodicLarge_periodic a 0)
      (periodicLarge_periodic a (a, 0)) (periodicLarge_periodic a (0, a))
      ((z.2 - z.1) / a) (-z.2 / a) (z.1 / a))
    (periodicCoreField_eq_combination3 ha z)]
  exact viscousSobolev_combination3 m _ _ _
    (periodicLarge_contDiff ha 0) (periodicLarge_contDiff ha (a, 0))
    (periodicLarge_contDiff ha (0, a)) (periodicLarge_periodic a 0)
    (periodicLarge_periodic a (a, 0)) (periodicLarge_periodic a (0, a))
    ((z.2 - z.1) / a) (-z.2 / a) (z.1 / a)

theorem coreConvection_eq_extendedProfiles (m : ℕ) {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1) (z : Plane) :
    coreConvection m ha z =
      (((z.2 - z.1) / a) * (-z.2 / a)) • extendedProfile m ha hR 7 +
      (((z.2 - z.1) / a) * (z.1 / a)) • extendedProfile m ha hR 8 +
      ((-z.2 / a) * (z.1 / a)) • extendedProfile m ha hR 9 :=
  coreSelfConvection_eq_mixed m ha hsmall z

theorem coreState_mem_actuatorSpace (m : ℕ) {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (z : Plane) :
    coreState m ha z ∈ actuatorSpace m ha hR := by
  rw [coreState_eq_profiles m ha hR z]
  exact (actuatorSpace m ha hR).add_mem
    ((actuatorSpace m ha hR).add_mem
      ((actuatorSpace m ha hR).smul_mem _ (profile_mem_actuatorSpace m ha hR 0))
      ((actuatorSpace m ha hR).smul_mem _ (profile_mem_actuatorSpace m ha hR 1)))
    ((actuatorSpace m ha hR).smul_mem _ (profile_mem_actuatorSpace m ha hR 2))

theorem coreViscosity_mem_actuatorSpace (m : ℕ) {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (z : Plane) :
    coreViscosity m ha z ∈ actuatorSpace m ha hR := by
  rw [coreViscosity_eq_profiles m ha hR z]
  exact (actuatorSpace m ha hR).add_mem
    ((actuatorSpace m ha hR).add_mem
      ((actuatorSpace m ha hR).smul_mem _ (profile_mem_actuatorSpace m ha hR 3))
      ((actuatorSpace m ha hR).smul_mem _ (profile_mem_actuatorSpace m ha hR 4)))
    ((actuatorSpace m ha hR).smul_mem _ (profile_mem_actuatorSpace m ha hR 5))

/-- Scalar coefficients in the explicit order V0,V1,V2,AV0,AV1,AV2,W,
Q01,Q02,Q12. The last three directions are virtual auxiliary profiles. -/
def forceCoefficients (a ν amp δ : ℝ) (z : Plane) (t : ℝ) : Fin 10 → ℝ :=
  ![(δ ^ 2)⁻¹ * deriv returnPulse (t / δ) * ((z.2 - z.1) / a),
    (δ ^ 2)⁻¹ * deriv returnPulse (t / δ) * (-z.2 / a),
    (δ ^ 2)⁻¹ * deriv returnPulse (t / δ) * (z.1 / a),
    δ⁻¹ * (ν * returnPulse (t / δ)) * ((z.2 - z.1) / a),
    δ⁻¹ * (ν * returnPulse (t / δ)) * (-z.2 / a),
    δ⁻¹ * (ν * returnPulse (t / δ)) * (z.1 / a),
    δ⁻¹ * (amp * injectionPulse (t / δ)),
    (δ ^ 2)⁻¹ * (returnPulse (t / δ)) ^ 2 * (((z.2 - z.1) / a) * (-z.2 / a)),
    (δ ^ 2)⁻¹ * (returnPulse (t / δ)) ^ 2 * (((z.2 - z.1) / a) * (z.1 / a)),
    (δ ^ 2)⁻¹ * (returnPulse (t / δ)) ^ 2 * ((-z.2 / a) * (z.1 / a))]

/-- The actual derivative/convection/viscosity force is exactly the
displayed finite linear combination, not merely assigned that form. -/
theorem auxiliaryForce_eq_ten_profiles (m : ℕ) {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1)
    (ν amp δ : ℝ) (z : Plane) (t : ℝ) :
    auxiliaryForce m ha hR ν amp δ z t =
      ∑ i : Fin 10, forceCoefficients a ν amp δ z t i • extendedProfile m ha hR i := by
  rw [auxiliaryForce_eq_coefficients, coreState_eq_profiles m ha hR z,
    coreViscosity_eq_profiles m ha hR z,
    coreConvection_eq_extendedProfiles m ha hR hsmall z]
  simp only [forceCoefficients, Fin.sum_univ_succ, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ, smul_add, smul_smul, mul_assoc]
  change _ =
    ((δ ^ 2)⁻¹ * (deriv returnPulse (t / δ) * ((z.2 - z.1) / a))) • profile m ha hR 0 +
    (((δ ^ 2)⁻¹ * (deriv returnPulse (t / δ) * (-z.2 / a))) • profile m ha hR 1 +
    (((δ ^ 2)⁻¹ * (deriv returnPulse (t / δ) * (z.1 / a))) • profile m ha hR 2 +
    ((δ⁻¹ * (ν * (returnPulse (t / δ) * ((z.2 - z.1) / a)))) • profile m ha hR 3 +
    ((δ⁻¹ * (ν * (returnPulse (t / δ) * (-z.2 / a)))) • profile m ha hR 4 +
    ((δ⁻¹ * (ν * (returnPulse (t / δ) * (z.1 / a)))) • profile m ha hR 5 +
    ((δ⁻¹ * (amp * injectionPulse (t / δ))) • centeredSobolev m hR 0 +
    (((δ ^ 2)⁻¹ * ((returnPulse (t / δ)) ^ 2 *
      (((z.2 - z.1) / a) * (-z.2 / a)))) • extendedProfile m ha hR 7 +
    (((δ ^ 2)⁻¹ * ((returnPulse (t / δ)) ^ 2 *
      (((z.2 - z.1) / a) * (z.1 / a)))) • extendedProfile m ha hR 8 +
    (((δ ^ 2)⁻¹ * ((returnPulse (t / δ)) ^ 2 *
      ((-z.2 / a) * (z.1 / a)))) • extendedProfile m ha hR 9 + 0)))))))))
  abel

theorem auxiliaryForce_mem_extendedSpace (m : ℕ) {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1)
    (ν amp δ : ℝ) (z : Plane) (t : ℝ) :
    auxiliaryForce m ha hR ν amp δ z t ∈ extendedSpace m ha hR := by
  rw [auxiliaryForce_eq_ten_profiles m ha hR hsmall ν amp δ z t]
  exact (extendedSpace m ha hR).sum_mem (fun i _ =>
    (extendedSpace m ha hR).smul_mem _ (extendedProfile_mem m ha hR i))

/-- A smooth finite-span auxiliary control with compact support strictly
inside its prescribed positive time interval. -/
theorem auxiliaryForce_admissible (m : ℕ) {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1) (hδ : 0 < δ)
    (ν amp : ℝ) (z : Plane) :
    (∀ t, auxiliaryForce m ha hR ν amp δ z t ∈ extendedSpace m ha hR) ∧
    ContDiff ℝ (⊤ : ℕ∞) (auxiliaryForce m ha hR ν amp δ z) ∧
    HasCompactSupport (auxiliaryForce m ha hR ν amp δ z) ∧
    tsupport (auxiliaryForce m ha hR ν amp δ z) ⊆ Ioo 0 δ :=
  ⟨auxiliaryForce_mem_extendedSpace m ha hR hsmall ν amp δ z,
    auxiliaryForce_contDiff m ha hR ν amp δ z,
    auxiliaryForce_hasCompactSupport m ha hR hδ ν amp z,
    auxiliaryForce_tsupport_inside_time_interval m ha hR hδ ν amp z⟩

theorem auxiliaryForce_at_scaled_time (m : ℕ) {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hδ : δ ≠ 0) (ν amp : ℝ) (z : Plane) (r : ℝ) :
    auxiliaryForce m ha hR ν amp δ z (δ * r) =
      PhysicalScaling.scaledAuxiliaryForce m (physicalBackground a z r)
        (physicalBackground_contDiff ha z r)
        (fun p n => physicalBackground_periodic a z p r n)
        (deriv (background m ha z) r) (source m hR amp r) δ ν := by
  have hr : (δ * r) / δ = r := by field_simp
  simp only [auxiliaryForce, PhysicalScaling.scaledAuxiliaryForce, hr, inv_pow]

theorem background_physical_hasDerivAt (m : ℕ) {a : ℝ}
    (ha : 0 < a) (z : Plane) (r : ℝ) :
    HasDerivAt (fun t => planarSobolev m (physicalBackground a z t)
      (physicalBackground_contDiff ha z t)
      (fun p n => physicalBackground_periodic a z p t n))
      (deriv (background m ha z) r) r := by
  have heq : (fun t => planarSobolev m (physicalBackground a z t)
      (physicalBackground_contDiff ha z t)
      (fun p n => physicalBackground_periodic a z p t n)) = background m ha z :=
    funext (fun t => (background_eq_physical m ha z t).symm)
  rw [heq, background_deriv]
  exact background_hasDerivAt m ha z r

/-- The actual Sobolev realization of the physical return ansatz. -/
def rescaledReturnCurve (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane)
    (v : ℝ → Plane → Plane) (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p) (δ : ℝ) : ℝ → Sobolev (m : ℝ) :=
  PhysicalScaling.timeRescaledSobolev m (physicalBackground a z) v
    (physicalBackground_contDiff ha z) hv
    (fun t p n => physicalBackground_periodic a z p t n) hvp δ

/-- Exact rescaling for this concrete compact-core background and this
same auxiliary force. The only temporal hypothesis concerns the supplied
remainder curve; the background's genuine derivative has been proved. -/
theorem return_rescaled_residual (m : ℕ) {a R δ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hδ : δ ≠ 0) (ν amp : ℝ) (z : Plane)
    (v : ℝ → Plane → Plane) (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p)
    (vdot : Sobolev (m : ℝ)) (r : ℝ)
    (hvd : HasDerivAt (fun t => planarSobolev m (v t) (hv t) (hvp t)) vdot r) :
    PhysicalScaling.navierStokesResidual m
      (PhysicalScaling.timeRescaledField (physicalBackground a z) v δ (δ * r))
      (PhysicalScaling.timeRescaledField_contDiff (physicalBackground_contDiff ha z) hv δ (δ * r))
      (PhysicalScaling.timeRescaledField_periodic
        (fun t p n => physicalBackground_periodic a z p t n) hvp δ (δ * r))
      (deriv (rescaledReturnCurve m ha z v hv hvp δ) (δ * r))
      (auxiliaryForce m ha hR ν amp δ z (δ * r)) ν =
      δ⁻¹ • PhysicalScaling.perturbationResidual m (physicalBackground a z r) (v r)
        (physicalBackground_contDiff ha z r) (hv r)
        (fun p n => physicalBackground_periodic a z p r n) (hvp r)
        vdot (source m hR amp r) δ ν := by
  rw [auxiliaryForce_at_scaled_time m ha hR hδ ν amp z r]
  exact PhysicalScaling.physical_time_rescaled_residual m (physicalBackground a z) v
    (physicalBackground_contDiff ha z) hv
    (fun t p n => physicalBackground_periodic a z p t n) hvp
    (deriv (background m ha z) r) vdot (source m hR amp r) δ ν r hδ
    (background_physical_hasDerivAt m ha z r) hvd

theorem rescaledReturnCurve_zero (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane)
    (v : ℝ → Plane → Plane) (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p) (δ : ℝ) :
    rescaledReturnCurve m ha z v hv hvp δ 0 = planarSobolev m (v 0) (hv 0) (hvp 0) := by
  unfold rescaledReturnCurve
  rw [PhysicalScaling.timeRescaledSobolev_eq, zero_div,
    ← background_eq_physical m ha z 0, background_zero, smul_zero, zero_add]

theorem rescaledReturnCurve_endpoint (m : ℕ) {a δ : ℝ}
    (ha : 0 < a) (hδ : δ ≠ 0) (z : Plane)
    (v : ℝ → Plane → Plane) (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p) :
    rescaledReturnCurve m ha z v hv hvp δ δ = planarSobolev m (v 1) (hv 1) (hvp 1) := by
  unfold rescaledReturnCurve
  rw [PhysicalScaling.timeRescaledSobolev_eq, div_self hδ,
    ← background_eq_physical m ha z 1, background_one, smul_zero, zero_add]

end FlowAnalysis.AuxiliaryForce
