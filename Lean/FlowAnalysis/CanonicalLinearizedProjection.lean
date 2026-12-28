module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PlanarSpacetimeCommutator
public import FlowAnalysis.GlobalBackgroundEndpoints

@[expose] public section

/-!
# Canonical physical projection of a smooth linearized transport solution

The only input equation is the actual unprojected linearized equation.
The scalar potential is the already constructed zero-mean solution of
the periodic Poisson equation, and all regularity of the projected state,
pressure and physical force is proved from input smoothness.  The force
correction is the background curl times the quarter-turn of the potential
gradient.  Thus the nonlocal projection of the state introduces no new
spatial support into the force outside the background curl support.
-/

noncomputable section

namespace FlowAnalysis.CanonicalLinearizedProjection

open Set Periodization PeriodicStationarity PhysicalStress GlobalVectorCalculus
open GlobalBackgroundEvolution GlobalBackgroundForces CoreTransportSobolev
open TorusFourier TorusSobolev SmoothSobolev SobolevLens PhysicalQuadratic
open TorusSolenoidal ActuatorMean MixedLinearity LocalTorusForcing

abbrev Plane := ℝ × ℝ
abbrev SpaceTime := ℝ × Plane

/-- Input regularity and lattice periodicity, with no equation or output
regularity built into the structure. -/
structure Family where
  value : ℝ → Plane → Plane
  smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry value)
  periodic : ∀ t x n, value t (x + shift 1 n) = value t x

namespace Family

theorem slice_smooth (Y : Family) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Y.value t) := slice_contDiff Y.value Y.smooth t

end Family

def potential (Y : Family) (t : ℝ) : Plane → ℝ :=
  SmoothHelmholtz.physicalPotential (Y.value t) (Y.slice_smooth t) (Y.periodic t)

theorem potential_joint_smooth (Y : Family) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (potential Y)) :=
  NormalizedParametricHelmholtz.canonical_physicalPotential_joint_contDiff
    Y.value Y.smooth Y.periodic

theorem potential_smooth (Y : Family) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (potential Y t) :=
  SmoothHelmholtz.physicalPotential_contDiff _ _ _

theorem potential_periodic (Y : Family) (t : ℝ) (x : Plane) (n : Lattice) :
    potential Y t (x + shift 1 n) = potential Y t x :=
  SmoothHelmholtz.physicalPotential_periodic _ _ _ x n

def state (Y : Family) (t : ℝ) : Plane → Plane :=
  SmoothHelmholtz.smoothLerayPhysical (Y.value t) (Y.slice_smooth t) (Y.periodic t)

theorem state_eq_add_gradient (Y : Family) (t : ℝ) (x : Plane) :
    state Y t x = Y.value t x + planarGradient (potential Y t) x := rfl

theorem state_joint_smooth (Y : Family) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (state Y)) :=
  NormalizedParametricHelmholtz.canonical_smoothLerayPhysical_joint_contDiff
    Y.value Y.smooth Y.periodic

theorem state_smooth (Y : Family) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (state Y t) :=
  SmoothHelmholtz.smoothLerayPhysical_contDiff _ _ _

theorem state_periodic (Y : Family) (t : ℝ) (x : Plane) (n : Lattice) :
    state Y t (x + shift 1 n) = state Y t x :=
  SmoothHelmholtz.smoothLerayPhysical_periodic _ _ _ x n

theorem state_divergence (Y : Family) (t : ℝ) (x : Plane) :
    divergence (state Y t) x = 0 :=
  SmoothHelmholtz.smoothLerayPhysical_divergence _ _ _ x

def stateFamily (Y : Family) : Family where
  value := state Y
  smooth := state_joint_smooth Y
  periodic := state_periodic Y

theorem state_sobolev (Y : Family) (m : ℕ) (t : ℝ) :
    planarSobolev m (state Y t) (state_smooth Y t) (state_periodic Y t) =
      projection (m : ℝ) (planarSobolev m (Y.value t) (Y.slice_smooth t) (Y.periodic t)) :=
  (SmoothHelmholtz.projection_planarSobolev m _ _ _).symm

theorem state_norm_le (Y : Family) (m : ℕ) (t : ℝ) :
    ‖planarSobolev m (state Y t) (state_smooth Y t) (state_periodic Y t)‖ ≤
      ‖planarSobolev m (Y.value t) (Y.slice_smooth t) (Y.periodic t)‖ := by
  rw [state_sobolev]
  exact projection_norm_le _ _

theorem state_mean (Y : Family) (m : ℕ) (t : ℝ) :
    mean (planarSobolev m (state Y t) (state_smooth Y t) (state_periodic Y t)).1 =
      mean (planarSobolev m (Y.value t) (Y.slice_smooth t) (Y.periodic t)).1 := by
  rw [state_sobolev, projection_mean]

/-- Smooth physical representatives are determined by their Sobolev image. -/
theorem physical_eq_of_planarSobolev_eq (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ x n, u (x + shift 1 n) = u x)
    (hvp : ∀ x n, v (x + shift 1 n) = v x)
    (he : planarSobolev m u hu hup = planarSobolev m v hv hvp) : u = v := by
  have hz : planarSobolev m (fun x => u x + (-1 : ℝ) • v x)
      (hu.add (contDiff_const.fun_smul hv))
      (fun x n => congrArg₂ (· + ·) (hup x n)
        (congrArg (fun z : Plane => (-1 : ℝ) • z) (hvp x n))) = 0 := by
    rw [planarSobolev_add m u (fun x => (-1 : ℝ) • v x) hu (contDiff_const.fun_smul hv)
      hup (fun x n => congrArg (fun z : Plane => (-1 : ℝ) • z) (hvp x n)),
      planarSobolev_smul m v hv hvp (-1), he]
    simp
  have h := GlobalBackgroundEndpoints.physical_eq_zero_of_planarSobolev_eq_zero
    m _ _ _ hz
  funext x
  have hx := congrFun h x
  simpa only [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] using hx

/-- If an endpoint is divergence-free, the canonical physical projection
fixes it pointwise, not only as an L2 equivalence class. -/
theorem state_eq_of_divergence_zero (Y : Family) (t : ℝ)
    (hd : ∀ x, divergence (Y.value t) x = 0) : state Y t = Y.value t := by
  apply physical_eq_of_planarSobolev_eq 0 _ _ (state_smooth Y t) (Y.slice_smooth t)
    (state_periodic Y t) (Y.periodic t)
  rw [state_sobolev]
  exact projection_ofPeriodicPlanar_of_divergence_zero 0 _ _ _ hd

def force (U Y H : Family) (t : ℝ) (x : Plane) : Plane :=
  H.value t x + planarCurl (U.value t) x • quarterTurn (planarGradient (potential Y t) x)

theorem curl_joint_smooth (U : Family) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : SpaceTime => planarCurl (U.value q.1) q.2) :=
  (ParametricHelmholtz.spatialDerivative_joint_contDiff
    (F := fun t x => (U.value t x).2) U.smooth.snd (1, 0)).sub
    (ParametricHelmholtz.spatialDerivative_joint_contDiff
      (F := fun t x => (U.value t x).1) U.smooth.fst (0, 1))

theorem force_joint_smooth (U Y H : Family) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (force U Y H)) := by
  have hg := ParametricHelmholtz.planarGradient_joint_contDiff (potential_joint_smooth Y)
  exact H.smooth.add ((curl_joint_smooth U).smul (hg.snd.neg.prodMk hg.fst))

theorem force_smooth (U Y H : Family) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (force U Y H t) :=
  (force_joint_smooth U Y H).comp (contDiff_const.prodMk contDiff_id)

theorem force_periodic (U Y H : Family) (t : ℝ) (x : Plane) (n : Lattice) :
    force U Y H t (x + shift 1 n) = force U Y H t x := by
  simp only [force, H.periodic, planarCurl_periodic (U.periodic t),
    planarGradient_periodic (potential_periodic Y t)]

def forceFamily (U Y H : Family) : Family where
  value := force U Y H
  smooth := force_joint_smooth U Y H
  periodic := force_periodic U Y H

/-- This is minus the pressure when the pressure gradient is placed on
the left of the standard linearized Euler equation. -/
def pressure (U Y : Family) (t : ℝ) (x : Plane) : ℝ :=
  PlanarSpacetimeCommutator.transportPressure (Function.uncurry U.value)
    (Function.uncurry (potential Y)) (t, x)

theorem pressure_joint_smooth (U Y : Family) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (pressure U Y)) := by
  have hD := (potential_joint_smooth Y).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (hD.clm_apply contDiff_const).add (hD.clm_apply (contDiff_const.prodMk U.smooth))

theorem pressure_smooth (U Y : Family) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (pressure U Y t) :=
  (pressure_joint_smooth U Y).comp (contDiff_const.prodMk contDiff_id)

theorem joint_fderiv_periodic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ → Plane → V) (hp : ∀ t x n, F t (x + shift 1 n) = F t x)
    (t : ℝ) (x : Plane) (n : Lattice) :
    fderiv ℝ (Function.uncurry F) (t, x + shift 1 n) =
      fderiv ℝ (Function.uncurry F) (t, x) := by
  have he : (t, x + shift 1 n) = (t, x) + ((0 : ℝ), shift 1 n) := by
    ext <;> simp
  rw [he, ← fderiv_comp_add_right]
  congr 1
  funext q
  change F (q.1 + 0) (q.2 + shift 1 n) = F q.1 q.2
  simpa only [add_zero] using hp q.1 q.2 n

theorem pressure_periodic (U Y : Family) (t : ℝ) (x : Plane) (n : Lattice) :
    pressure U Y t (x + shift 1 n) = pressure U Y t x := by
  simp only [pressure, PlanarSpacetimeCommutator.transportPressure,
    joint_fderiv_periodic _ (potential_periodic Y), Function.uncurry_apply_pair, U.periodic]

theorem state_eq_joint_gradientAddition (Y : Family) :
    Function.uncurry (state Y) = PlanarSpacetimeCommutator.gradientAddition
      (Function.uncurry Y.value) (Function.uncurry (potential Y)) := by
  funext q
  rw [PlanarSpacetimeCommutator.gradientAddition,
    PlanarSpacetimeCommutator.spatialGradient_eq_slice _
      ((potential_joint_smooth Y).differentiable (by simp) q)]
  rfl

/-- The complete physical linearized Euler equation, including the actual
pressure and localized physical force, follows from the genuine raw equation. -/
theorem physical_equation (U Y H : Family)
    (heq : ∀ t x, timeDerivative Y.value t x +
      transport (U.value t) (Y.value t) x + transport (Y.value t) (U.value t) x = H.value t x)
    (t : ℝ) (x : Plane) :
    timeDerivative (state Y) t x + transport (U.value t) (state Y t) x +
      transport (state Y t) (U.value t) x =
        force U Y H t x + planarGradient (pressure U Y t) x := by
  have he : PlanarSpacetimeCommutator.linearizedOperator
      (Function.uncurry U.value) (Function.uncurry Y.value) (t, x) = H.value t x := by
    rw [PlanarSpacetimeCommutator.linearizedOperator_eq_physical _ _ U.smooth Y.smooth]
    exact heq t x
  have hc := PlanarSpacetimeCommutator.corrected_linearized_equation
    (h := Function.uncurry H.value)
    (U.smooth.differentiable (by simp) (t, x))
    (Y.smooth.differentiable (by simp) (t, x))
    ((contDiff_infty.mp (potential_joint_smooth Y) 2).contDiffAt) he
  rw [← state_eq_joint_gradientAddition Y,
    PlanarSpacetimeCommutator.linearizedOperator_eq_physical _ _ U.smooth
      (state_joint_smooth Y), PlanarSpacetimeCommutator.correctedForce,
    PlanarSpacetimeCommutator.skewCorrection_eq_curl,
    PlanarSpacetimeCommutator.curl_eq_slice _ (U.smooth.differentiable (by simp) (t, x)),
    PlanarSpacetimeCommutator.spatialGradient_eq_slice _
      ((potential_joint_smooth Y).differentiable (by simp) (t, x))] at hc
  have hp := PlanarSpacetimeCommutator.spatialGradient_eq_slice
    (Function.uncurry (pressure U Y)) ((pressure_joint_smooth U Y).differentiable (by simp) (t, x))
  change _ = _ + PlanarSpacetimeCommutator.spatialGradient
    (Function.uncurry (pressure U Y)) (t, x) at hc
  rw [hp] at hc
  exact hc

theorem force_tsupport_subset (U Y H : Family) (t : ℝ) :
    tsupport (force U Y H t) ⊆ tsupport (H.value t) ∪ tsupport (planarCurl (U.value t)) := by
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro x hx
  by_contra hn
  have hh := image_eq_zero_of_notMem_tsupport (not_or.mp hn).1
  have hc := image_eq_zero_of_notMem_tsupport (not_or.mp hn).2
  exact hx (by simp [force, hh, hc])

theorem force_time_tsupport_subset (U Y H : Family) :
    tsupport (force U Y H) ⊆ tsupport H.value ∪ tsupport U.value := by
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro t ht
  by_contra hn
  have hh := image_eq_zero_of_notMem_tsupport (not_or.mp hn).1
  have hu := image_eq_zero_of_notMem_tsupport (not_or.mp hn).2
  apply ht
  funext x
  simp [force, hh, hu, planarCurl, directional]

theorem force_quotient_tsupport_subset (U Y H : Family) (t : ℝ)
    (K : Set Torus) (hK : IsClosed K)
    (hH : tsupport (H.value t) ⊆ toTorus ⁻¹' K)
    (hU : tsupport (planarCurl (U.value t)) ⊆ toTorus ⁻¹' K) :
    tsupport (TorusSmooth.vectorContinuous (ofPeriodicPlanar (force U Y H t)
      (force_smooth U Y H t) (force_periodic U Y H t))) ⊆ K :=
  quotient_tsupport_subset _ _ _ K hK ((force_tsupport_subset U Y H t).trans
    (union_subset hH hU))

end FlowAnalysis.CanonicalLinearizedProjection
