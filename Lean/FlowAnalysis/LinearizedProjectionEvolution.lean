module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.CanonicalLinearizedProjection
public import FlowAnalysis.SmoothSobolevFamily

@[expose] public section

/-!
# Actual Sobolev evolution of the canonical projected connection

Joint physical smoothness supplies genuine time derivatives in H^m.  The
physical pressure identity can therefore be projected to the actual Leray
equation without an assumed Sobolev time derivative.  A constant raw mean
then implies zero mean of the physical force itself: the full Leray map
preserves, rather than suppresses, the zero Fourier mode.
-/

noncomputable section

namespace FlowAnalysis.LinearizedProjectionEvolution

open Set Periodization PeriodicStationarity PhysicalStress GlobalVectorCalculus
open GlobalBackgroundEvolution GlobalBackgroundForces CoreTransportSobolev
open TorusFourier FourierLeray TorusSobolev SmoothSobolev SobolevLens PhysicalQuadratic
open TorusSolenoidal ActuatorMean MixedLinearity CanonicalLinearizedProjection

abbrev Plane := ℝ × ℝ

def realization (Y : Family) (m : ℕ) (t : ℝ) : Sobolev (m : ℝ) :=
  planarSobolev m (Y.value t) (Y.slice_smooth t) (Y.periodic t)

def derivativeRealization (Y : Family) (m : ℕ) (t : ℝ) : Sobolev (m : ℝ) :=
  planarSobolev m (timeDerivative Y.value t) (timeDerivative_contDiff Y.value Y.smooth t)
    (timeDerivative_periodic Y.value Y.smooth Y.periodic t)

theorem realization_hasDerivAt (Y : Family) (m : ℕ) (t : ℝ) :
    HasDerivAt (realization Y m) (derivativeRealization Y m t) t :=
  SmoothSobolevFamily.hasDerivAt_planarSobolev m Y.value Y.smooth Y.periodic t

theorem realization_contDiff (Y : Family) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (realization Y m) :=
  SmoothSobolevFamily.contDiff_planarSobolev m Y.value Y.smooth Y.periodic

theorem state_realization (Y : Family) (m : ℕ) (t : ℝ) :
    realization (stateFamily Y) m t = projection (m : ℝ) (realization Y m t) :=
  state_sobolev Y m t

theorem state_derivative (Y : Family) (m : ℕ) (t : ℝ) :
    derivativeRealization (stateFamily Y) m t =
      projection (m : ℝ) (derivativeRealization Y m t) := by
  have hz := realization_hasDerivAt (stateFamily Y) m t
  have hy := SmoothSobolevFamily.hasDerivAt_projected_planarSobolev
    m Y.value Y.smooth Y.periodic t
  have he : realization (stateFamily Y) m =
      fun s => projection (m : ℝ) (realization Y m s) := funext (state_realization Y m)
  rw [he] at hz
  exact hz.unique hy

theorem projection_state_derivative (Y : Family) (m : ℕ) (t : ℝ) :
    projection (m : ℝ) (derivativeRealization (stateFamily Y) m t) =
      derivativeRealization (stateFamily Y) m t := by
  rw [state_derivative, projection_idempotent]

/-- The actual projected equation at every integer Sobolev order. -/
theorem projected_equation (U Y H : Family)
    (heq : ∀ t x, timeDerivative Y.value t x +
      transport (U.value t) (Y.value t) x + transport (Y.value t) (U.value t) x = H.value t x)
    (m : ℕ) (t : ℝ) :
    derivativeRealization (stateFamily Y) m t +
      projectedMixed m (U.value t) (state Y t) (U.slice_smooth t) (state_smooth Y t)
        (U.periodic t) (state_periodic Y t) =
      projection (m : ℝ) (realization (forceFamily U Y H) m t) := by
  let hd := timeDerivative_contDiff (state Y) (state_joint_smooth Y) t
  let hdp := timeDerivative_periodic (state Y) (state_joint_smooth Y) (state_periodic Y) t
  let hm := physicalMixed_contDiff (U.slice_smooth t) (state_smooth Y t)
  let hmp := physicalMixed_periodic (U.periodic t) (state_periodic Y t)
  let hg := planarGradient_contDiff (pressure_smooth U Y t)
  let hgp := planarGradient_periodic (pressure_periodic U Y t)
  have he : (fun x => timeDerivative (state Y) t x + physicalMixed (U.value t) (state Y t) x) =
      fun x => force U Y H t x + planarGradient (pressure U Y t) x := by
    funext x
    simpa only [physicalMixed, ← add_assoc] using physical_equation U Y H heq t x
  have hs := congrArg (projection (m : ℝ))
    (planarSobolev_congr m _ _ (hd.add hm) ((force_smooth U Y H t).add hg)
      (fun x n => congrArg₂ (· + ·) (hdp x n) (hmp x n))
      (fun x n => congrArg₂ (· + ·) (force_periodic U Y H t x n) (hgp x n)) he)
  rw [planarSobolev_add m _ _ hd hm hdp hmp,
    planarSobolev_add m _ _ (force_smooth U Y H t) hg (force_periodic U Y H t) hgp,
    map_add, map_add, projection_planarGradient m _ (pressure_smooth U Y t)
      (pressure_periodic U Y t), add_zero] at hs
  change projection (m : ℝ) (derivativeRealization (stateFamily Y) m t) +
    projectedMixed m (U.value t) (state Y t) (U.slice_smooth t) (state_smooth Y t)
      (U.periodic t) (state_periodic Y t) = _ at hs
  rw [projection_state_derivative] at hs
  exact hs

/-- The derivative is the actual projected force minus the full mixed
convection, with no time-regularity premise beyond joint physical smoothness. -/
theorem hasDerivAt_projected_equation (U Y H : Family)
    (heq : ∀ t x, timeDerivative Y.value t x +
      transport (U.value t) (Y.value t) x + transport (Y.value t) (U.value t) x = H.value t x)
    (m : ℕ) (t : ℝ) :
    HasDerivAt (realization (stateFamily Y) m)
      (projection (m : ℝ) (realization (forceFamily U Y H) m t) -
        projectedMixed m (U.value t) (state Y t) (U.slice_smooth t) (state_smooth Y t)
          (U.periodic t) (state_periodic Y t)) t := by
  have h := realization_hasDerivAt (stateFamily Y) m t
  have he := projected_equation U Y H heq m t
  have hd : derivativeRealization (stateFamily Y) m t =
      projection (m : ℝ) (realization (forceFamily U Y H) m t) -
        projectedMixed m (U.value t) (state Y t) (U.slice_smooth t) (state_smooth Y t)
          (U.periodic t) (state_periodic Y t) := eq_sub_iff_add_eq.mpr he
  rw [hd] at h
  exact h

/-- A genuine mean-preserving raw path produces a zero-mean physical
force.  Solenoidality is required only of the prescribed background. -/
theorem force_mean_zero (U Y H : Family)
    (heq : ∀ t x, timeDerivative Y.value t x +
      transport (U.value t) (Y.value t) x + transport (Y.value t) (U.value t) x = H.value t x)
    (hU : ∀ t x, divergence (U.value t) x = 0)
    (m : ℕ) (c : Coefficient) (hm : ∀ t, mean (realization Y m t).1 = c) (t : ℝ) :
    mean (realization (forceFamily U Y H) m t).1 = 0 := by
  have hzm : ∀ s, mean (realization (stateFamily Y) m s).1 = c := by
    intro s
    rw [state_realization, projection_mean]
    exact hm s
  have hdt := mean_derivative_zero_of_constant_mean (m : ℝ)
    (realization_hasDerivAt (stateFamily Y) m t) hzm
  have he := projected_equation U Y H heq m t
  rw [← projection_mean, ← he]
  change meanLinear (m : ℝ) (_ + _) = 0
  rw [map_add, meanLinear_apply, meanLinear_apply, hdt,
    projectedMixed_mean_zero m _ _ (U.slice_smooth t) (state_smooth Y t)
      (U.periodic t) (state_periodic Y t) (hU t) (state_divergence Y t), zero_add]

end FlowAnalysis.LinearizedProjectionEvolution
