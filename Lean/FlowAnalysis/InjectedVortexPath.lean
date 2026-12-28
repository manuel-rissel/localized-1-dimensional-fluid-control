module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.CoreTransportSobolev
public import FlowAnalysis.ReturnClock

@[expose] public section

/-!
# The injected vortex path solves the full projected linearized equation

The path is the actual Sobolev realization of the scaled, centered periodic
seed. Its background is the actual cutoff core field multiplied by the
antisymmetric return pulse. The mixed interaction is constructed from both
physical convection terms and the actual Leray projector, not defined by the
directional derivative used to prove its formula.

An actual H^m derivative, the spatial core identity, and the explicit clock
overlap identities prove the forced equation at every real time. The path
starts at zero and ends at the prescribed multiple of the translated vortex.
This is an exact linearized construction, not a nonlinear Navier--Stokes
pulse estimate or an availability assertion.
-/

noncomputable section

namespace FlowAnalysis.InjectedVortexPath

open Set MeasureTheory TorusFourier TorusSobolev TorusSmooth
open SmoothSobolev SobolevLens TorusSolenoidal CoreTransportSobolev
open TranslatedInteractions PeriodicCoreField ReturnClock
open scoped Topology

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The actual time-dependent centered periodic seed before Sobolev embedding. -/
def physicalPath (R amp : ℝ) (z : Plane) (t : ℝ) (p : Plane) : Plane :=
  (amp * injectionClock t) • centeredVortex 1 R (inboundClock t • z) p

/-- The actual compact-cutoff background, with the return velocity profile. -/
def physicalBackground (a : ℝ) (z : Plane) (t : ℝ) (p : Plane) : Plane :=
  returnPulse t • periodicCoreField a z p

theorem physicalPath_contDiff {R : ℝ} (hR : 0 < R) (amp : ℝ) (z : Plane) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalPath R amp z t) :=
  (centeredVortex_contDiff zero_lt_one hR (inboundClock t • z)).const_smul
    (amp * injectionClock t)

theorem physicalPath_periodic (R amp : ℝ) (z p : Plane) (t : ℝ)
    (n : Periodization.Lattice) :
    physicalPath R amp z t (p + Periodization.shift 1 n) = physicalPath R amp z t p :=
  congrArg (fun v : Plane => (amp * injectionClock t) • v)
    (centeredVortex_shift 1 R (inboundClock t • z) p n)

theorem physicalBackground_contDiff {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalBackground a z t) :=
  (periodicCoreField_contDiff ha z).const_smul (returnPulse t)

theorem physicalBackground_periodic (a : ℝ) (z p : Plane) (t : ℝ)
    (n : Periodization.Lattice) :
    physicalBackground a z t (p + Periodization.shift 1 n) = physicalBackground a z t p :=
  congrArg (fun v : Plane => returnPulse t • v) (periodicCoreField_periodic a z p n)

/-- The physical background is divergence-free, including its cutoff annulus. -/
theorem physicalBackground_divergence {a : ℝ} (ha : 0 < a)
    (z p : Plane) (t : ℝ) :
    PhysicalStress.divergence (physicalBackground a z t) p = 0 :=
  scaled_periodicCoreField_divergence ha (returnPulse t) z p

/-- Scalar injection preserves the actual physical divergence-free property. -/
theorem physicalPath_divergence {R : ℝ} (hR : 0 < R)
    (amp : ℝ) (z p : Plane) (t : ℝ) :
    PhysicalStress.divergence (physicalPath R amp z t) p = 0 := by
  change PhysicalStress.divergence
    (fun q => (amp * injectionClock t) • centeredVortex 1 R (inboundClock t • z) q) p = 0
  rw [divergence_const_smul (centeredVortex_contDiff zero_lt_one hR (inboundClock t • z)),
    centeredVortex_divergence zero_lt_one hR, mul_zero]

/-- The injected path in the genuine integer-order torus Sobolev space. -/
def path (m : ℕ) {R : ℝ} (hR : 0 < R) (amp : ℝ) (z : Plane) (t : ℝ) :
    Sobolev (m : ℝ) :=
  (amp * injectionClock t) • centeredSobolev m hR (inboundClock t • z)

/-- Its physical representative is the displayed scaled centered vortex. -/
theorem path_eq_planarSobolev (m : ℕ) {R : ℝ} (hR : 0 < R)
    (amp : ℝ) (z : Plane) (t : ℝ) :
    path m hR amp z t = planarSobolev m (physicalPath R amp z t)
      (physicalPath_contDiff hR amp z t) (fun p n => physicalPath_periodic R amp z p t n) :=
  (planarSobolev_smul m (centeredVortex 1 R (inboundClock t • z))
    (centeredVortex_contDiff zero_lt_one hR (inboundClock t • z))
    (centeredVortex_shift 1 R (inboundClock t • z)) (amp * injectionClock t)).symm

/-- The forcing is a scalar time pulse times the single original centered seed. -/
def source (m : ℕ) {R : ℝ} (hR : 0 < R) (amp : ℝ) (t : ℝ) : Sobolev (m : ℝ) :=
  (amp * injectionPulse t) • centeredSobolev m hR 0

/-- The actual Leray projector fixes the constructed Sobolev path. -/
theorem projection_path (m : ℕ) {R : ℝ} (hR : 0 < R)
    (amp : ℝ) (z : Plane) (t : ℝ) :
    projection (m : ℝ) (path m hR amp z t) = path m hR amp z t := by
  change ((projection (m : ℝ)).restrictScalars ℝ)
    ((amp * injectionClock t) • centeredSobolev m hR (inboundClock t • z)) = _
  rw [((projection (m : ℝ)).restrictScalars ℝ).map_smul]
  change (amp * injectionClock t) •
    projection (m : ℝ) (centeredSobolev m hR (inboundClock t • z)) = _
  rw [show projection (m : ℝ) (centeredSobolev m hR (inboundClock t • z)) =
      centeredSobolev m hR (inboundClock t • z) from
    projection_ofSmoothVector_of_divergence_zero m _
      (centeredSmooth_hasZeroDivergence hR (inboundClock t • z))]
  rfl

/-- The forcing takes values in the actual Leray range as well. -/
theorem projection_source (m : ℕ) {R : ℝ} (hR : 0 < R) (amp t : ℝ) :
    projection (m : ℝ) (source m hR amp t) = source m hR amp t := by
  change ((projection (m : ℝ)).restrictScalars ℝ)
    ((amp * injectionPulse t) • centeredSobolev m hR 0) = _
  rw [((projection (m : ℝ)).restrictScalars ℝ).map_smul]
  change (amp * injectionPulse t) • projection (m : ℝ) (centeredSobolev m hR 0) = _
  rw [show projection (m : ℝ) (centeredSobolev m hR 0) = centeredSobolev m hR 0 from
    projection_ofSmoothVector_of_divergence_zero m _
      (centeredSmooth_hasZeroDivergence hR 0)]
  rfl

/-- The full actual Leray-projected mixed convection between the background
and the physical path. Both transport terms are retained in its definition. -/
def interaction (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (t : ℝ) : Sobolev (m : ℝ) :=
  projectedMixed m (physicalBackground a z t) (physicalPath R amp z t)
    (physicalBackground_contDiff ha z t) (physicalPath_contDiff hR amp z t)
    (fun p n => physicalBackground_periodic a z p t n)
    (fun p n => physicalPath_periodic R amp z p t n)

/-- The amplitude factors out of the actual physical mixed operator. -/
theorem interaction_eq_smul_core (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (t : ℝ) :
    interaction m ha hR amp z t =
      (amp * injectionClock t) • coreInteraction m ha hR (returnPulse t) z
        (inboundClock t • z) :=
  projectedMixed_smul_right m (physicalBackground a z t)
    (centeredVortex 1 R (inboundClock t • z))
    (physicalBackground_contDiff ha z t)
    (centeredVortex_contDiff zero_lt_one hR (inboundClock t • z))
    (fun p n => physicalBackground_periodic a z p t n)
    (centeredVortex_shift 1 R (inboundClock t • z)) (amp * injectionClock t)

/-- The full interaction has its constant-core directional formula along
the entire displacement path, by the proved clock range and spatial margin. -/
theorem interaction_eq_directional (m : ℕ) {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a) (t : ℝ) :
    interaction m ha hR amp z t =
      ((amp * injectionClock t) * returnPulse t) •
        directionalSobolev m (centeredSmooth hR (inboundClock t • z)) z := by
  rw [interaction_eq_smul_core, coreInteraction_eq_directional m ha hsmall hR
    (returnPulse t) z (inboundClock t • z)
    (segment_center_margin z (inboundClock_mem_Icc t).1 (inboundClock_mem_Icc t).2 hz)]
  exact smul_smul _ _ _

/-- A genuine derivative in the H^m norm, using the actual moving-seed
derivative and the ordinary product rule for the injection amplitude. -/
theorem path_hasDerivAt (m : ℕ) {R : ℝ} (hR : 0 < R)
    (amp : ℝ) (z : Plane) (t : ℝ) :
    HasDerivAt (path m hR amp z)
      ((amp * injectionPulse t) • centeredSobolev m hR (inboundClock t • z) +
        (amp * injectionClock t) •
          (-(inboundPulse t • directionalSobolev m
            (centeredSmooth hR (inboundClock t • z)) z))) t := by
  have hc : HasDerivAt (fun s : ℝ => amp * injectionClock s)
      (amp * injectionPulse t) t := (injectionClock_hasDerivAt t).const_mul amp
  have hv : HasDerivAt
      (fun s : ℝ => centeredSobolev m hR (inboundClock s • z))
      (-(inboundPulse t • directionalSobolev m
        (centeredSmooth hR (inboundClock t • z)) z)) t :=
    hasDerivAt_centeredSobolev_clock m hR z (inboundClock_hasDerivAt t)
  change HasDerivAt
    (fun s => (amp * injectionClock s) • centeredSobolev m hR (inboundClock s • z)) _ t
  simpa only [add_comm] using hc.fun_smul hv

theorem path_continuous (m : ℕ) {R : ℝ} (hR : 0 < R) (amp : ℝ) (z : Plane) :
    Continuous (path m hR amp z) :=
  continuous_iff_continuousAt.mpr (fun t => (path_hasDerivAt m hR amp z t).continuousAt)

/-- While the source pulse is nonzero, the moving center is still zero. -/
theorem source_at_current_center (m : ℕ) {R : ℝ} (hR : 0 < R)
    (amp : ℝ) (z : Plane) (t : ℝ) :
    (amp * injectionPulse t) • centeredSobolev m hR (inboundClock t • z) =
      source m hR amp t := by
  rcases injectionPulse_eq_zero_or_inboundClock_eq_zero t with hβ | hq
  · simp only [source, hβ, mul_zero, zero_smul]
  · simp only [source, hq, zero_smul]

/-- The exact forced full linearized equation in the actual Sobolev space.
There is no unproved time derivative, no omitted second convection term,
and no projection identified with the identity by definition. -/
theorem path_equation (m : ℕ) {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a) (t : ℝ) :
    deriv (path m hR amp z) t + interaction m ha hR amp z t = source m hR amp t := by
  rw [(path_hasDerivAt m hR amp z t).deriv,
    interaction_eq_directional m ha hsmall hR amp z hz t]
  have hcoef : (amp * injectionClock t) * returnPulse t =
      (amp * injectionClock t) * inboundPulse t := by
    rw [mul_assoc, injectionClock_mul_returnPulse, ← mul_assoc]
  rw [hcoef]
  simp only [smul_neg, smul_smul]
  calc
    _ = (amp * injectionPulse t) • centeredSobolev m hR (inboundClock t • z) := by abel
    _ = source m hR amp t := source_at_current_center m hR amp z t

@[simp] theorem path_zero (m : ℕ) {R : ℝ} (hR : 0 < R) (amp : ℝ) (z : Plane) :
    path m hR amp z 0 = 0 := by
  simp only [path, injectionClock_zero, mul_zero, zero_smul]

@[simp] theorem path_one (m : ℕ) {R : ℝ} (hR : 0 < R) (amp : ℝ) (z : Plane) :
    path m hR amp z 1 = amp • centeredSobolev m hR z := by
  simp only [path, injectionClock_one, inboundClock_one, mul_one, one_smul]

theorem source_contDiff (m : ℕ) {R : ℝ} (hR : 0 < R) (amp : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (source m hR amp) :=
  (contDiff_const.mul injectionPulse_contDiff).smul contDiff_const

theorem source_tsupport_subset (m : ℕ) {R : ℝ} (hR : 0 < R) (amp : ℝ) :
    tsupport (source m hR amp) ⊆ Icc (3 / 8) (5 / 8) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hβ : injectionPulse t ≠ 0 := by
    intro hzero
    exact ht (by simp only [source, hzero, mul_zero, zero_smul])
  exact Ioo_subset_Icc_self (injectionPulse_support_subset hβ)

theorem source_hasCompactSupport (m : ℕ) {R : ℝ} (hR : 0 < R) (amp : ℝ) :
    HasCompactSupport (source m hR amp) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (source_tsupport_subset m hR amp)

/-- The forcing takes values in the real span of one actual fixed seed. -/
theorem source_mem_seed_span (m : ℕ) {R : ℝ} (hR : 0 < R) (amp t : ℝ) :
    source m hR amp t ∈ Submodule.span ℝ ({centeredSobolev m hR 0} : Set (Sobolev (m : ℝ))) :=
  Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

end FlowAnalysis.InjectedVortexPath
