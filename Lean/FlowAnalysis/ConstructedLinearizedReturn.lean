module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.AutonomousLinearizedEuler
public import FlowAnalysis.LinearizedReturn

@[expose] public section

/-!
# An actual full linearized return with arbitrary smooth solenoidal initial velocity

The autonomous homogeneous velocity is the constructed characteristic
vorticity evolution, actual Biot--Savart reconstruction, and retained physical
mean. Its full projected mixed-convection equation is proved by
`AutonomousLinearizedEuler`; it is not an input to the return construction.
The explicit return clock and injected compact vortex therefore give
an actual forced linearized trajectory with exact initial value and translated
vortex increment. Solenoidality is inherited from the actual constructed
homogeneous velocity and the injected physical vortex.

No nonlinear Navier--Stokes solution, singular pulse limit, finite-actuator
replacement, or final controllability conclusion is claimed by this module.
-/

noncomputable section

namespace FlowAnalysis.ConstructedLinearizedReturn

open Set TorusSobolev CoreTransportSobolev RealSmoothSobolev PhysicalStress
open PeriodicCoreField InjectedVortexPath AutonomousLinearizedEuler

abbrev Plane := ℝ × ℝ

/-- The actual periodized three-vortex cutoff background as a smooth field. -/
def core {a : ℝ} (ha : 0 < a) (z : Plane) : SmoothField :=
  ⟨periodicCoreField a z, periodicCoreField_contDiff ha z, periodicCoreField_periodic a z⟩

theorem core_divergence {a : ℝ} (ha : 0 < a) (z x : Plane) :
    divergence (core ha z : Plane → Plane) x = 0 :=
  periodicCoreField_divergence ha z x

/-- A concrete homogeneous velocity family constructed from the prescribed
initial velocity; no homogeneous solution curve is supplied. -/
def homogeneousField {a : ℝ} (ha : 0 < a) (z : Plane) (v : SmoothField) (s : ℝ) : SmoothField :=
  fromVelocity (core ha z) v (core_divergence ha z) s

def homogeneous {a : ℝ} (ha : 0 < a) (z : Plane) (v : SmoothField)
    (s : ℝ) : Plane → Plane := homogeneousField ha z v s

theorem homogeneous_smooth {a : ℝ} (ha : 0 < a) (z : Plane) (v : SmoothField) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (homogeneous ha z v s) := smooth (homogeneousField ha z v s)

theorem homogeneous_periodic {a : ℝ} (ha : 0 < a) (z : Plane) (v : SmoothField)
    (s : ℝ) (x : Plane) (n : Periodization.Lattice) :
    homogeneous ha z v s (x + Periodization.shift 1 n) = homogeneous ha z v s x :=
  periodic (homogeneousField ha z v s) x n

/-- The arbitrary initial velocity is recovered pointwise. -/
theorem homogeneousField_initial {a : ℝ} (ha : 0 < a) (z : Plane) (v : SmoothField)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0) : homogeneousField ha z v 0 = v :=
  fromVelocity_initial (core ha z) v (core_divergence ha z) hv

/-- The autonomous homogeneous evolution is supplied by
the actual constructed full linearized Euler solution. -/
theorem homogeneous_hasDerivAt {a : ℝ} (ha : 0 < a) (z : Plane) (v : SmoothField)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0) (m : ℕ)
    (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) :
    HasDerivAt
      (LinearizedReturn.homogeneousCurve m (homogeneous ha z v)
        (homogeneous_smooth ha z v) (homogeneous_periodic ha z v))
      (-LinearizedReturn.autonomousInteraction m (homogeneous ha z v)
        (homogeneous_smooth ha z v) (homogeneous_periodic ha z v) ha z s) s :=
  fromVelocity_hasDerivAt (core ha z) v (core_divergence ha z) hv m s hs

theorem homogeneous_divergence {a : ℝ} (ha : 0 < a) (z : Plane) (v : SmoothField)
    (s : ℝ) (x : Plane) : divergence (homogeneous ha z v s) x = 0 :=
  fromVelocity_divergence (core ha z) v (core_divergence ha z) s x

/-- The actual physical return field is the homogeneous round trip plus the
independently constructed injected compact vortex. -/
def physical {a : ℝ} (ha : 0 < a) (R amp : ℝ) (z : Plane) (v : SmoothField)
    (t : ℝ) : Plane → Plane :=
  LinearizedReturn.totalPhysical (homogeneous ha z v) R amp z t

theorem physical_smooth {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (physical ha R amp z v t) :=
  LinearizedReturn.totalPhysical_contDiff (homogeneous ha z v) (homogeneous_smooth ha z v)
    hR amp z t

theorem physical_periodic {a : ℝ} (ha : 0 < a) (R amp : ℝ) (z : Plane) (v : SmoothField)
    (t : ℝ) (x : Plane) (n : Periodization.Lattice) :
    physical ha R amp z v t (x + Periodization.shift 1 n) = physical ha R amp z v t x :=
  LinearizedReturn.totalPhysical_periodic (homogeneous ha z v) (homogeneous_periodic ha z v)
    R amp z x t n

def path (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField) (t : ℝ) : Sobolev (m : ℝ) :=
  LinearizedReturn.totalPath m (homogeneous ha z v) (homogeneous_smooth ha z v)
    (homogeneous_periodic ha z v) hR amp z t

/-- The interaction contains both convection terms and the actual Leray projector. -/
def interaction (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField) (t : ℝ) : Sobolev (m : ℝ) :=
  LinearizedReturn.totalInteraction m (homogeneous ha z v) (homogeneous_smooth ha z v)
    (homogeneous_periodic ha z v) ha hR amp z t

theorem path_physical (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField) (t : ℝ) :
    path m ha hR amp z v t = planarSobolev m (physical ha R amp z v t)
      (physical_smooth ha hR amp z v t) (physical_periodic ha R amp z v t) :=
  LinearizedReturn.totalPath_eq_planarSobolev m (homogeneous ha z v)
    (homogeneous_smooth ha z v) (homogeneous_periodic ha z v) hR amp z t

/-- The full forced equation holds with an actual Hm derivative at every
real time. Its only dynamical input is the constructed autonomous theorem. -/
theorem path_hasDerivAt (m : ℕ) {a R : ℝ} (ha : 0 < a) (hsmall : 8 * a < 1)
    (hR : 0 < R) (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (v : SmoothField) (hv : ∀ x, divergence (v : Plane → Plane) x = 0) (t : ℝ) :
    HasDerivAt (path m ha hR amp z v)
      (source m hR amp t - interaction m ha hR amp z v t) t :=
  LinearizedReturn.totalPath_hasDerivAt m (homogeneous ha z v)
    (homogeneous_smooth ha z v) (homogeneous_periodic ha z v) ha hsmall hR amp z hz
    (homogeneous_hasDerivAt ha z v hv m) t

theorem path_equation (m : ℕ) {a R : ℝ} (ha : 0 < a) (hsmall : 8 * a < 1)
    (hR : 0 < R) (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (v : SmoothField) (hv : ∀ x, divergence (v : Plane → Plane) x = 0) (t : ℝ) :
    deriv (path m ha hR amp z v) t + interaction m ha hR amp z v t = source m hR amp t := by
  rw [(path_hasDerivAt m ha hsmall hR amp z hz v hv t).deriv, sub_add_cancel]

theorem path_initial (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0) :
    path m ha hR amp z v 0 = realize m v := by
  rw [path, LinearizedReturn.totalPath_zero]
  change realize m (homogeneousField ha z v 0) = realize m v
  rw [homogeneousField_initial ha z v hv]

/-- The final increment is exactly the prescribed translated vortex;
the arbitrary initial velocity has returned unchanged. -/
theorem path_final (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0) :
    path m ha hR amp z v 1 = realize m v + amp • centeredSobolev m hR z := by
  rw [path, LinearizedReturn.totalPath_one]
  change realize m (homogeneousField ha z v 0) + amp • centeredSobolev m hR z = _
  rw [homogeneousField_initial ha z v hv]

theorem physical_divergence {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField) (t : ℝ) (x : Plane) :
    divergence (physical ha R amp z v t) x = 0 :=
  LinearizedReturn.totalPhysical_divergence (homogeneous ha z v) (homogeneous_smooth ha z v)
    hR amp z (fun s _ x => homogeneous_divergence ha z v s x) t x

theorem projection_path (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (v : SmoothField) (t : ℝ) :
    projection (m : ℝ) (path m ha hR amp z v t) = path m ha hR amp z v t :=
  LinearizedReturn.projection_totalPath m (homogeneous ha z v) (homogeneous_smooth ha z v)
    (homogeneous_periodic ha z v) hR amp z
    (fun s _ x => homogeneous_divergence ha z v s x) t

/-- The unconditional constructed linearized return: actual full equation,
actual solenoidality and both exact endpoints, for any smooth solenoidal
initial velocity. No homogeneous-curve or evolution-existence hypothesis remains. -/
theorem complete_return (m : ℕ) {a R : ℝ} (ha : 0 < a) (hsmall : 8 * a < 1)
    (hR : 0 < R) (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (v : SmoothField) (hv : ∀ x, divergence (v : Plane → Plane) x = 0) :
    (∀ t, HasDerivAt (path m ha hR amp z v)
      (source m hR amp t - interaction m ha hR amp z v t) t) ∧
    (∀ t, projection (m : ℝ) (path m ha hR amp z v t) = path m ha hR amp z v t) ∧
    path m ha hR amp z v 0 = realize m v ∧
    path m ha hR amp z v 1 = realize m v + amp • centeredSobolev m hR z :=
  ⟨path_hasDerivAt m ha hsmall hR amp z hz v hv, projection_path m ha hR amp z v,
    path_initial m ha hR amp z v hv, path_final m ha hR amp z v hv⟩


/-- The actual trajectory is continuous at every requested Sobolev order. -/
theorem path_continuous (m : ℕ) {a R : ℝ} (ha : 0 < a) (hsmall : 8 * a < 1)
    (hR : 0 < R) (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (v : SmoothField) (hv : ∀ x, divergence (v : Plane → Plane) x = 0) :
    Continuous (path m ha hR amp z v) :=
  continuous_iff_continuousAt.mpr fun t =>
    (path_hasDerivAt m ha hsmall hR amp z hz v hv t).continuousAt

/-- The return uses a smooth time forcing in the fixed real span of the
single original seed. This concerns the linearized equation around its
explicit background; nonlinear physical-actuator replacement remains separate. -/
theorem complete_return_with_seed_control (m : ℕ) {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (v : SmoothField) (hv : ∀ x, divergence (v : Plane → Plane) x = 0) :
    ∃ g : ℝ → Sobolev (m : ℝ), ContDiff ℝ (⊤ : ℕ∞) g ∧
      tsupport g ⊆ Icc (3 / 8) (5 / 8) ∧
      (∀ t, g t ∈ Submodule.span ℝ ({centeredSobolev m hR 0} : Set (Sobolev (m : ℝ)))) ∧
      (∀ t, HasDerivAt (path m ha hR amp z v)
        (g t - interaction m ha hR amp z v t) t) ∧
      path m ha hR amp z v 0 = realize m v ∧
      path m ha hR amp z v 1 = realize m v + amp • centeredSobolev m hR z :=
  ⟨source m hR amp, source_contDiff m hR amp, source_tsupport_subset m hR amp,
    source_mem_seed_span m hR amp, path_hasDerivAt m ha hsmall hR amp z hz v hv,
    path_initial m ha hR amp z v hv, path_final m ha hR amp z v hv⟩

end FlowAnalysis.ConstructedLinearizedReturn
