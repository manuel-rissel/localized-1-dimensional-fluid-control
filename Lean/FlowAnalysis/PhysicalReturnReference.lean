module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ConstructedLinearizedReturn
public import FlowAnalysis.AuxiliaryForce
public import FlowAnalysis.PhysicalEnergy
public import FlowAnalysis.PhysicalPhaseSpace

@[expose] public section

/-!
# The constructed local return as one actual physical reference

The background and the full linearized return are bundled as actual smooth
periodic physical fields, independently of Sobolev order. Their realizations
are proved to be the already constructed return curves. The full mixed
equation, both endpoints, and solenoidality are therefore conclusions of
those constructions, rather than assumptions on a supplied reference.

All compact-time bounds required by the hydrodynamic limit are derived from
the fixed background, source, and constructed reference. No nonlinear
solution or parameter-dependent high bound is involved in these constants.
-/

noncomputable section

namespace FlowAnalysis.PhysicalReturnReference

open Set RealSmoothSobolev TorusSobolev CoreTransportSobolev PhysicalStress
open ReturnClock PhysicalQuadratic PhysicalEnergy Periodization TranslatedInteractions

abbrev Plane := ℝ × ℝ

/-- The same physical return background in every Sobolev order. -/
def background {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) : SmoothField :=
  returnPulse t • ConstructedLinearizedReturn.core ha z

theorem background_eq_physical {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) :
    (background ha z t : Plane → Plane) = InjectedVortexPath.physicalBackground a z t := rfl

theorem realize_background (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) :
    realize m (background ha z t) = AuxiliaryForce.background m ha z t := by
  rw [background, map_smul]
  rfl

def backgroundDerivative (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) :
    Sobolev (m : ℝ) :=
  deriv returnPulse t • realize m (ConstructedLinearizedReturn.core ha z)

theorem backgroundDerivative_eq (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) :
    backgroundDerivative m ha z t = deriv (AuxiliaryForce.background m ha z) t := by
  rw [AuxiliaryForce.background_deriv]
  rfl

theorem background_hasDerivAt (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) :
    HasDerivAt (fun r => realize m (background ha z r))
      (backgroundDerivative m ha z t) t := by
  change HasDerivAt (fun r => realize m (background ha z r))
    (deriv returnPulse t • AuxiliaryForce.coreState m ha z) t
  simpa only [realize_background] using
    AuxiliaryForce.background_hasDerivAt m ha z t

theorem background_continuous (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) :
    Continuous (fun t => realize m (background ha z t)) :=
  continuous_iff_continuousAt.mpr fun t => (background_hasDerivAt m ha z t).continuousAt

theorem background_divergence {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) (p : Plane) :
    divergence (background ha z t : Plane → Plane) p = 0 := by
  rw [background, PhysicalPhaseSpace.divergence_smul,
    ConstructedLinearizedReturn.core_divergence, mul_zero]

theorem background_zero {a : ℝ} (ha : 0 < a) (z : Plane) : background ha z 0 = 0 := by
  simp only [background, returnPulse_eq_zero_left (by norm_num : (0 : ℝ) ≤ 1 / 8), zero_smul]

theorem background_one {a : ℝ} (ha : 0 < a) (z : Plane) : background ha z 1 = 0 := by
  simp only [background, returnPulse_eq_zero_right (by norm_num : (7 / 8 : ℝ) ≤ 1), zero_smul]

/-- A centered physical vortex, without choosing a Sobolev realization. -/
def vortex {R : ℝ} (hR : 0 < R) (z : Plane) : SmoothField :=
  ⟨centeredVortex 1 R z, centeredVortex_contDiff zero_lt_one hR z,
    centeredVortex_shift 1 R z⟩

@[simp] theorem realize_vortex (m : ℕ) {R : ℝ} (hR : 0 < R) (z : Plane) :
    realize m (vortex hR z) = centeredSobolev m hR z := rfl

/-- The full physical linearized return was already constructed from the
actual autonomous vorticity evolution and injected vortex. -/
def state {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (amp : ℝ)
    (z : Plane) (v : SmoothField) (t : ℝ) : SmoothField :=
  ⟨ConstructedLinearizedReturn.physical ha R amp z v t,
    ConstructedLinearizedReturn.physical_smooth ha hR amp z v t,
    ConstructedLinearizedReturn.physical_periodic ha R amp z v t⟩

theorem realize_state (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField) (t : ℝ) :
    realize m (state ha hR amp z v t) = ConstructedLinearizedReturn.path m ha hR amp z v t :=
  (ConstructedLinearizedReturn.path_physical m ha hR amp z v t).symm

/-- The operator in the constructed equation is the literal full projected
mixed convection of the bundled physical background and state. -/
theorem interaction_eq (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField) (t : ℝ) :
    ConstructedLinearizedReturn.interaction m ha hR amp z v t =
      projectedMixed m (background ha z t) (state ha hR amp z v t)
        (smooth _) (smooth _) (periodic _) (periodic _) := rfl

def stateDerivative (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField) (t : ℝ) : Sobolev (m : ℝ) :=
  InjectedVortexPath.source m hR amp t - ConstructedLinearizedReturn.interaction m ha hR amp z v t

theorem state_hasDerivAt (m : ℕ) {a R : ℝ} (ha : 0 < a) (hsmall : 8 * a < 1)
    (hR : 0 < R) (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (v : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0) (t : ℝ) :
    HasDerivAt (fun r => realize m (state ha hR amp z v r))
      (stateDerivative m ha hR amp z v t) t := by
  simpa only [realize_state, stateDerivative] using
    ConstructedLinearizedReturn.path_hasDerivAt m ha hsmall hR amp z hz v hv t

theorem state_equation (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField) (t : ℝ) :
    stateDerivative m ha hR amp z v t +
      projectedMixed m (background ha z t) (state ha hR amp z v t)
        (smooth _) (smooth _) (periodic _) (periodic _) = InjectedVortexPath.source m hR amp t := by
  rw [stateDerivative, ← interaction_eq, sub_add_cancel]

theorem state_divergence {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField) (t : ℝ) (p : Plane) :
    divergence (state ha hR amp z v t : Plane → Plane) p = 0 :=
  ConstructedLinearizedReturn.physical_divergence ha hR amp z v t p

theorem state_initial {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) : state ha hR amp z v 0 = v := by
  apply realize_injective 0
  rw [realize_state, ConstructedLinearizedReturn.path_initial 0 ha hR amp z v hv]

theorem state_terminal {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    state ha hR amp z v 1 = v + amp • vortex hR z := by
  apply realize_injective 0
  rw [realize_state, ConstructedLinearizedReturn.path_final 0 ha hR amp z v hv,
    map_add, map_smul, realize_vortex]

theorem state_continuous (m : ℕ) {a R : ℝ} (ha : 0 < a) (hsmall : 8 * a < 1)
    (hR : 0 < R) (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (v : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    Continuous (fun t => realize m (state ha hR amp z v t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (state_hasDerivAt m ha hsmall hR amp z hz v hv t).continuousAt

/-- Compactness gives the fixed reference high bound in any requested
order, with no nonlinear solution or small parameter present. -/
theorem exists_state_bound (n : ℕ) {a R : ℝ} (ha : 0 < a) (hsmall : 8 * a < 1)
    (hR : 0 < R) (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (v : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖realize n (state ha hR amp z v t)‖ ≤ V := by
  obtain ⟨V, hV⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (state_continuous n ha hsmall hR amp z hz v hv).continuousOn
  exact ⟨max 0 V, le_max_left _ _, fun t ht => (hV t ht).trans (le_max_right _ _)⟩

theorem exists_background_bound (n : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖realize n (background ha z t)‖ ≤ D := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (background_continuous n ha z).continuousOn
  exact ⟨max 0 D, le_max_left _ _, fun t ht => (hD t ht).trans (le_max_right _ _)⟩

theorem exists_source_bound (n : ℕ) {R : ℝ} (hR : 0 < R) (amp : ℝ) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖InjectedVortexPath.source n hR amp t‖ ≤ F := by
  obtain ⟨F, hF⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (InjectedVortexPath.source_contDiff n hR amp).continuous.continuousOn
  exact ⟨max 0 F, le_max_left _ _, fun t ht => (hF t ht).trans (le_max_right _ _)⟩

/-- The actual derivative supremum of a scalar multiple is controlled by
the same physical derivative supremum. No continuity of the supremum as a
time-dependent function is required. -/
theorem derivativeBound_smul_le (c : ℝ) (v : SmoothField) :
    derivativeBound (c • v : SmoothField) ≤ |c| * derivativeBound (v : Plane → Plane) := by
  apply csSup_le
  · exact ⟨_, 0, by simp [unitCell, Prod.le_def], rfl⟩
  · rintro y ⟨p, hp, rfl⟩
    change ‖fderiv ℝ (c • (v : Plane → Plane)) p‖ ≤ _
    rw [fderiv_const_smul ((smooth v).differentiable (by simp) p), norm_smul,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_fderiv_le_derivativeBound v (smooth v) hp) (abs_nonneg c)

/-- A uniform physical derivative bound follows from the fixed core and
the compact-time scalar return pulse. It precedes every nonlinear family. -/
theorem exists_background_derivative_bound {a : ℝ} (ha : 0 < a) (z : Plane) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      derivativeBound (background ha z t : Plane → Plane) ≤ D := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    returnPulse_contDiff.continuous.continuousOn
  have hcore : 0 ≤ derivativeBound (ConstructedLinearizedReturn.core ha z : Plane → Plane) :=
    derivativeBound_nonneg _ (smooth _)
  refine ⟨max 0 B * derivativeBound (ConstructedLinearizedReturn.core ha z : Plane → Plane),
    mul_nonneg (le_max_left _ _) hcore, ?_⟩
  intro t ht
  have hpulse : |returnPulse t| ≤ max 0 B := by
    simpa only [Real.norm_eq_abs] using (hB t ht).trans (le_max_right 0 B)
  exact (derivativeBound_smul_le (returnPulse t) (ConstructedLinearizedReturn.core ha z)).trans
    (mul_le_mul_of_nonneg_right hpulse hcore)

end FlowAnalysis.PhysicalReturnReference
