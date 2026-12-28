module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RigidPeriodic
public import FlowAnalysis.SmoothSobolevFamily

/-!
# Moving radial vortices in the actual periodic Euler linearization

The center follows a smooth curve. Joint physical smoothness gives the
time derivative in every Sobolev norm. For the rigid-rotation center
equation this derivative cancels the full projected Euler interaction.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.RigidEvolution

open Set Filter FlowAnalysis
open Periodization PeriodicVortices TranslatedInteractions LocalCoreTransport
open CoreTransportSobolev TorusSolenoidal TorusSobolev SobolevLens SobolevTranslation
open SmoothSobolev GlobalBackgroundEvolution
open LargePeriodicStationarity
open scoped Topology

abbrev Plane := ℝ × ℝ

theorem moving_joint_smooth (u : Plane → Plane) (q : ℝ → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun s => translate (q s) u)) :=
  hu.comp (contDiff_snd.sub (hq.comp contDiff_fst))

theorem moving_periodic (u : Plane → Plane) (q : ℝ → Plane)
    (hp : ∀ p n, u (p + shift 1 n) = u p) (t : ℝ) (p : Plane) (n : Lattice) :
    translate (q t) u (p + shift 1 n) = translate (q t) u p := by
  unfold translate
  rw [show p + shift 1 n - q t = (p-q t) + shift 1 n by abel]
  exact hp _ n

/-- A curved translation path has the expected derivative in H^m,
proved from joint smoothness rather than assumed in a reference flow. -/
theorem moving_hasDerivAt (m : ℕ) (u : Plane → Plane) (q : ℝ → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hp : ∀ p n, u (p + shift 1 n) = u p) {t : ℝ} {q' : Plane}
    (hqt : HasDerivAt q q' t) :
    HasDerivAt (fun s => planarSobolev m (translate (q s) u)
      (translate_contDiff (q s) hu) (moving_periodic u q hp s))
      (-directionalSobolev m (ofPeriodicPlanar (translate (q t) u)
        (translate_contDiff (q t) hu) (moving_periodic u q hp t)) q') t := by
  let F : ℝ → Plane → Plane := fun s => translate (q s) u
  have hF := moving_joint_smooth u q hu hq
  have hFp := moving_periodic u q hp
  have hd := SmoothSobolevFamily.hasDerivAt_planarSobolev m F hF hFp t
  have he : timeDerivative F t = fun p => (-1 : ℝ) •
      planarDirectional (translate (q t) u) q' p := by
    funext p
    have h := (hasDerivAt_timeDerivative F hF t p).unique
      (hasDerivAt_moving_translate_directional (hu.differentiable (by simp)) hqt p)
    simpa only [neg_one_smul, planarDirectional] using h
  have heS : planarSobolev m (timeDerivative F t) (timeDerivative_contDiff F hF t)
      (timeDerivative_periodic F hF hFp t) =
      -directionalSobolev m (ofPeriodicPlanar (translate (q t) u)
        (translate_contDiff (q t) hu) (moving_periodic u q hp t)) q' := by
    rw [planarSobolev_congr m _ _ _
      ((planarDirectional_contDiff _ (translate_contDiff (q t) hu) q').const_smul (-1)) _
      (fun p n => congrArg (fun v : Plane => (-1 : ℝ) • v)
        (planarDirectional_periodic _ (hFp t) q' p n)) he]
    rw [planarSobolev_smul m (planarDirectional (translate (q t) u) q')
      (planarDirectional_contDiff _ (translate_contDiff (q t) hu) q')
      (planarDirectional_periodic _ (hFp t) q') (-1), neg_one_smul]
    unfold planarSobolev
    rw [← vectorDirectional_ofPeriodicPlanar]
    rfl
  rw [heS] at hd
  exact hd

/-- The canonical periodized cutoff vortex along any smooth center curve. -/
theorem centered_hasDerivAt (m : ℕ) {R : ℝ} (hR : 0 < R)
    (q : ℝ → Plane) (hq : ContDiff ℝ (⊤ : ℕ∞) q) {t : ℝ} {q' : Plane}
    (hqt : HasDerivAt q q' t) :
    HasDerivAt (fun s => centeredSobolev m hR (q s))
      (-directionalSobolev m (centeredSmooth hR (q t)) q') t := by
  have h := moving_hasDerivAt m (periodizeVector 1 (Cutoff.smallW R)) q
    (periodizeVector_contDiff zero_lt_one (Cutoff.smallW_contDiff R)
      (smallW_support_norm hR)) hq (periodizeVector_shift 1 (Cutoff.smallW R)) hqt
  have hsm := periodizeVector_contDiff zero_lt_one (Cutoff.smallW_contDiff R)
    (smallW_support_norm hR)
  have hpe := periodizeVector_shift 1 (Cutoff.smallW R)
  have hf : (fun s => centeredSobolev m hR (q s)) =
      fun s => planarSobolev m (translate (q s) (periodizeVector 1 (Cutoff.smallW R)))
        (translate_contDiff (q s) hsm) (moving_periodic _ q hpe s) := by
    funext s
    exact planarSobolev_congr m _ _ _ _ _ _ (centeredVortex_eq_translate 1 R (q s))
  have hv : centeredSmooth hR (q t) =
      ofPeriodicPlanar (translate (q t) (periodizeVector 1 (Cutoff.smallW R)))
        (translate_contDiff (q t) hsm) (moving_periodic _ q hpe t) :=
    ofPeriodicPlanar_congr _ _ _ _ _ _ (centeredVortex_eq_translate 1 R (q t))
  rw [hf, hv]
  exact h

/-- A rigidly rotating small vortex is an actual solution of the full
homogeneous linearized Euler equation about the periodic cutoff field U. -/
theorem centered_linearized_euler (m : ℕ) {R : ℝ} (hR : 0 < R)
    (U : Plane → Plane) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (c : Plane) (q : ℝ → Plane) (hq : ContDiff ℝ (⊤ : ℕ∞) q) {t : ℝ}
    (hqt : HasDerivAt q (RigidCore.J (q t-c)) t)
    (hcore : ∀ p ∈ tsupport (translate (q t) (Cutoff.smallW R)),
      U =ᶠ[𝓝 p] RigidCore.rotationField c) :
    HasDerivAt (fun s => centeredSobolev m hR (q s))
      (-projectedMixed m U (centeredVortex 1 R (q t)) hU
        (centeredVortex_contDiff zero_lt_one hR (q t)) hUp
        (centeredVortex_shift 1 R (q t))) t := by
  rw [RigidPeriodic.projected_small_on_rotation_core m hR U hU hUp c (q t) hcore]
  exact centered_hasDerivAt m hR q hq hqt

/-- Signed speed is allowed. The same identity therefore applies to the
forward and reverse rotations used in the conjugation argument. -/
theorem centered_linearized_euler_scaled (m : ℕ) {R : ℝ} (hR : 0 < R)
    (U : Plane → Plane) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (κ : ℝ) (c : Plane) (q : ℝ → Plane) (hq : ContDiff ℝ (⊤ : ℕ∞) q) {t : ℝ}
    (hqt : HasDerivAt q (κ • RigidCore.J (q t-c)) t)
    (hcore : ∀ p ∈ tsupport (translate (q t) (Cutoff.smallW R)),
      U =ᶠ[𝓝 p] RigidCore.rotationField c) :
    HasDerivAt (fun s => centeredSobolev m hR (q s))
      (-projectedMixed m (fun p => κ • U p) (centeredVortex 1 R (q t))
        (hU.const_smul κ) (centeredVortex_contDiff zero_lt_one hR (q t))
        (fun p n => congrArg (fun v : Plane => κ • v) (hUp p n))
        (centeredVortex_shift 1 R (q t))) t := by
  rw [MixedLinearity.projectedMixed_smul_left m U _ hU _ hUp _ κ,
    RigidPeriodic.projected_small_on_rotation_core m hR U hU hUp c (q t) hcore,
    ← directionalSobolev_smul_direction]
  exact centered_hasDerivAt m hR q hq hqt

/-- The same Sobolev differentiation formula for the medium and large
radial cutoff fields. -/
theorem large_hasDerivAt (m : ℕ) {a : ℝ} (ha : 0 < a)
    (q : ℝ → Plane) (hq : ContDiff ℝ (⊤ : ℕ∞) q) {t : ℝ} {q' : Plane}
    (hqt : HasDerivAt q q' t) :
    HasDerivAt (fun s => PeriodicCutoffs.largeSobolev false m ha (q s))
      (-directionalSobolev m (PeriodicCutoffs.largeSmooth false ha (q t)) q') t := by
  have hsm := periodizeVector_contDiff zero_lt_one (RadialCutoffs.largeV_contDiff false ha 0 0)
    (PeriodicCutoffs.largeV_centered_support_norm false ha)
  have hpe := periodizeVector_shift 1 (RadialCutoffs.largeV false a 0 0)
  have h := moving_hasDerivAt m (periodizeVector 1 (RadialCutoffs.largeV false a 0 0)) q
    hsm hq hpe hqt
  have hf : (fun s => PeriodicCutoffs.largeSobolev false m ha (q s)) =
      fun s => planarSobolev m (translate (q s) (periodizeVector 1 (RadialCutoffs.largeV false a 0 0)))
        (translate_contDiff (q s) hsm) (moving_periodic _ q hpe s) := by
    funext s
    exact planarSobolev_congr m _ _ _ _ _ _ (PeriodicCutoffs.periodize_largeV_eq_translate false 1 a (q s))
  have hv : PeriodicCutoffs.largeSmooth false ha (q t) =
      ofPeriodicPlanar (translate (q t) (periodizeVector 1 (RadialCutoffs.largeV false a 0 0)))
        (translate_contDiff (q t) hsm) (moving_periodic _ q hpe t) :=
    ofPeriodicPlanar_congr _ _ _ _ _ _ (PeriodicCutoffs.periodize_largeV_eq_translate false 1 a (q t))
  rw [hf, hv]
  exact h

/-- Rigid motion of each medium profile under the outer background,
including reversed angular velocity. -/
theorem large_linearized_euler_scaled (m : ℕ) {a : ℝ} (ha : 0 < a)
    (U : Plane → Plane) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (κ : ℝ) (c : Plane) (q : ℝ → Plane) (hq : ContDiff ℝ (⊤ : ℕ∞) q) {t : ℝ}
    (hqt : HasDerivAt q (κ • RigidCore.J (q t-c)) t)
    (hcore : ∀ p ∈ tsupport (RadialCutoffs.largeV false a (q t).1 (q t).2),
      U =ᶠ[𝓝 p] RigidCore.rotationField c) :
    HasDerivAt (fun s => PeriodicCutoffs.largeSobolev false m ha (q s))
      (-projectedMixed m (fun p => κ • U p) (PeriodicCutoffs.periodicLarge false a (q t))
        (hU.const_smul κ) (PeriodicCutoffs.periodicLarge_contDiff false ha (q t))
        (fun p n => congrArg (fun v : Plane => κ • v) (hUp p n))
        (PeriodicCutoffs.periodicLarge_periodic false a (q t))) t := by
  rw [MixedLinearity.projectedMixed_smul_left m U _ hU _ hUp _ κ,
    RigidPeriodic.projected_large_on_rotation_core m ha U hU hUp c (q t) hcore,
    ← directionalSobolev_smul_direction]
  exact large_hasDerivAt m ha q hq hqt

end ControlFoundations.RigidEvolution
