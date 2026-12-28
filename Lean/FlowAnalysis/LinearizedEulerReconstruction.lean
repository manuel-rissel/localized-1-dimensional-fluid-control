module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LinearizedVorticityEvolution
public import FlowAnalysis.PhysicalVorticityUniqueness
public import FlowAnalysis.PhysicalMeanDerivative
public import FlowAnalysis.LinearizedReturn

@[expose] public section

/-!
# Recovering the full homogeneous Euler equation from vorticity

The residual is the actual time derivative plus the canonical full Leray
projection of both convection terms.  The vorticity equation makes its curl
zero; solenoidality makes its divergence zero; preservation of the actual
velocity mean makes its mean zero.  Physical Hodge uniqueness then forces
the residual to vanish pointwise, and the genuine Sobolev derivative theorem
gives the full H^m evolution equation.

This is a converse to the vorticity reduction, with all nonlocal and zero-mode
information accounted for.  Existence of a smooth vorticity evolution is
not asserted or hidden in a structure of hypotheses.
-/

noncomputable section

namespace FlowAnalysis.LinearizedEulerReconstruction

open Set PhysicalStress PeriodicStationarity GlobalVectorCalculus
open GlobalBackgroundEvolution Periodization CoreTransportSobolev
open PlanarSpacetimeCommutator LinearizedVorticity LinearizedVorticityEvolution
open PhysicalMean PhysicalMeanDerivative PhysicalVorticityUniqueness
open CanonicalLinearizedProjection

abbrev Plane := ℝ × ℝ
abbrev SpaceTime := ℝ × Plane

def jointDivergence (F : SpaceTime → Plane) (q : SpaceTime) : ℝ :=
  (jointDirectional F firstDirection q).1 + (jointDirectional F secondDirection q).2

theorem jointDivergence_contDiff {F : SpaceTime → Plane}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) : ContDiff ℝ (⊤ : ℕ∞) (jointDivergence F) :=
  (jointDirectional_contDiff hF firstDirection).fst.add
    (jointDirectional_contDiff hF secondDirection).snd

theorem fderiv_jointDivergence {F : SpaceTime → Plane}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (d q : SpaceTime) :
    fderiv ℝ (jointDivergence F) q d = jointDivergence (jointDirectional F d) q := by
  have h₁ := (jointDirectional_contDiff hF firstDirection).differentiable (by simp) q
  have h₂ := (jointDirectional_contDiff hF secondDirection).differentiable (by simp) q
  change fderiv ℝ (fun a => (jointDirectional F firstDirection a).1 +
    (jointDirectional F secondDirection a).2) q d = _
  rw [fderiv_fun_add h₁.fst h₂.snd]
  simp only [add_apply, fderiv.fst h₁, fderiv.snd h₂,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst']
  rw [jointDirectional_commute hF firstDirection d,
    jointDirectional_commute hF secondDirection d]
  rfl

theorem jointDivergence_eq_slice (F : SpaceTime → Plane) {t : ℝ} {x : Plane}
    (hF : DifferentiableAt ℝ F (t, x)) :
    jointDivergence F (t, x) = divergence (fun y => F (t, y)) x := by
  have hs : DifferentiableAt ℝ (fun y => F (t, y)) x :=
    hF.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  change ((fderiv ℝ F (t, x)) (0, (1, 0))).1 +
    ((fderiv ℝ F (t, x)) (0, (0, 1))).2 =
      directional (fun y => (F (t, y)).1) (1, 0) x +
        directional (fun y => (F (t, y)).2) (0, 1) x
  rw [← fderiv_slice_apply F hF (1, 0), ← fderiv_slice_apply F hF (0, 1)]
  simp only [directional, fderiv.fst hs, fderiv.snd hs,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']

theorem divergence_hasDerivAt (w : ℝ → Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w)) (t : ℝ) (p : Plane) :
    HasDerivAt (fun s => divergence (w s) p) (divergence (timeDerivative w t) p) t := by
  have hd := ((jointDivergence_contDiff hw).differentiable (by simp) (t, p)).hasFDerivAt
    |>.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
  have he : (fun s => divergence (w s) p) =
      fun s => jointDivergence (Function.uncurry w) (s, p) := by
    funext s
    exact (jointDivergence_eq_slice (Function.uncurry w)
      (hw.differentiable (by simp) (s, p))).symm
  rw [he]
  have ht := jointDivergence_eq_slice
    (jointDirectional (Function.uncurry w) timeDirection)
    ((jointDirectional_contDiff hw timeDirection).differentiable (by simp) (t, p))
  change HasDerivAt (fun s => jointDivergence (Function.uncurry w) (s, p))
    (fderiv ℝ (jointDivergence (Function.uncurry w)) (t, p) timeDirection) t at hd
  rw [fderiv_jointDivergence hw timeDirection, ht] at hd
  exact hd

theorem divergence_timeDerivative_zero (Z : Family)
    (hdiv : ∀ t x, divergence (Z.value t) x = 0) (t : ℝ) (x : Plane) :
    divergence (timeDerivative Z.value t) x = 0 := by
  have hd := divergence_hasDerivAt Z.value Z.smooth t x
  have he : (fun s => divergence (Z.value s) x) = fun _ => 0 :=
    funext fun s => hdiv s x
  rw [he] at hd
  exact hd.unique (hasDerivAt_const t 0)

theorem physicalMean_timeDerivative_zero (Z : Family) (c : Plane)
    (hm : ∀ t, physicalMean (Z.value t) = c) (t : ℝ) :
    physicalMean (timeDerivative Z.value t) = 0 := by
  have hd := physicalMean_hasDerivAt Z.value Z.smooth t
  have he : (fun s => physicalMean (Z.value s)) = fun _ => c := funext hm
  rw [he] at hd
  exact hd.unique (hasDerivAt_const t c)

theorem projectedMixedPhysical_mean_zero (U Z : Family)
    (hUd : ∀ t x, divergence (U.value t) x = 0)
    (hZd : ∀ t x, divergence (Z.value t) x = 0) (t : ℝ) :
    physicalMean (projectedMixedPhysical (U.value t) (Z.value t)
      (U.slice_smooth t) (Z.slice_smooth t) (U.periodic t) (Z.periodic t)) = 0 := by
  apply (physicalMean_zero_iff 0 _ (projectedMixedPhysical_contDiff _ _ _ _ _ _)
    (projectedMixedPhysical_periodic _ _ _ _ _ _)).mpr
  rw [projectedMixedPhysical_planarSobolev]
  exact ActuatorMean.projectedMixed_mean_zero 0 _ _ _ _ _ _ (hUd t) (hZd t)

/-- This residual is formed from the actual projected velocity equation. -/
def residual (U Z : Family) (t : ℝ) (x : Plane) : Plane :=
  timeDerivative Z.value t x + projectedMixedPhysical (U.value t) (Z.value t)
    (U.slice_smooth t) (Z.slice_smooth t) (U.periodic t) (Z.periodic t) x

theorem residual_contDiff (U Z : Family) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (residual U Z t) :=
  (timeDerivative_contDiff Z.value Z.smooth t).add
    (projectedMixedPhysical_contDiff _ _ _ _ _ _)

theorem residual_periodic (U Z : Family) (t : ℝ) (x : Plane) (n : Lattice) :
    residual U Z t (x + shift 1 n) = residual U Z t x :=
  congrArg₂ (· + ·) (timeDerivative_periodic Z.value Z.smooth Z.periodic t x n)
    (projectedMixedPhysical_periodic _ _ _ _ _ _ x n)

theorem residual_divergence (U Z : Family)
    (hZd : ∀ t x, divergence (Z.value t) x = 0) (t : ℝ) (x : Plane) :
    divergence (residual U Z t) x = 0 := by
  unfold residual
  rw [LinearizedReturn.physical_divergence_add
    (timeDerivative_contDiff Z.value Z.smooth t)
    (projectedMixedPhysical_contDiff _ _ _ _ _ _),
    divergence_timeDerivative_zero Z hZd, projectedMixedPhysical_divergence, add_zero]

theorem residual_mean (U Z : Family)
    (hUd : ∀ t x, divergence (U.value t) x = 0)
    (hZd : ∀ t x, divergence (Z.value t) x = 0)
    (c : Plane) (hm : ∀ t, physicalMean (Z.value t) = c) (t : ℝ) :
    physicalMean (residual U Z t) = 0 := by
  unfold residual
  rw [physicalMean_add _ _ (timeDerivative_contDiff Z.value Z.smooth t).continuous
    (projectedMixedPhysical_contDiff _ _ _ _ _ _).continuous,
    physicalMean_timeDerivative_zero Z c hm, projectedMixedPhysical_mean_zero U Z hUd hZd,
    add_zero]

/-- Vorticity evolution, together with solenoidality and the true constant
mean, forces the entire physical projected equation. -/
theorem residual_zero_of_vorticity (U Z : Family)
    (hUd : ∀ t x, divergence (U.value t) x = 0)
    (hZd : ∀ t x, divergence (Z.value t) x = 0)
    (c : Plane) (hm : ∀ t, physicalMean (Z.value t) = c)
    (hvort : ∀ t x, deriv (fun s => vorticity Z.value s x) t +
      scalarTransport (U.value t) (vorticity Z.value t) x +
      scalarTransport (Z.value t) (planarCurl (U.value t)) x = 0) (t : ℝ) :
    residual U Z t = fun _ => 0 := by
  apply eq_zero_of_divergence_curl_mean_zero _ (residual_contDiff U Z t)
    (residual_periodic U Z t) (residual_divergence U Z hZd t)
  · intro x
    unfold residual
    rw [planarCurl_add (timeDerivative_contDiff Z.value Z.smooth t)
      (projectedMixedPhysical_contDiff _ _ _ _ _ _),
      planarCurl_projectedMixedPhysical _ _ _ _ _ _ (hUd t) (hZd t),
      ← vorticity_deriv Z.value Z.smooth]
    unfold vorticity at hvort ⊢
    simpa only [add_assoc] using hvort t x
  · exact residual_mean U Z hUd hZd c hm t

/-- The converse holds in each genuine integer-order Sobolev space. -/
theorem hasDerivAt_of_vorticity (U Z : Family)
    (hUd : ∀ t x, divergence (U.value t) x = 0)
    (hZd : ∀ t x, divergence (Z.value t) x = 0)
    (c : Plane) (hm : ∀ t, physicalMean (Z.value t) = c)
    (hvort : ∀ t x, deriv (fun s => vorticity Z.value s x) t +
      scalarTransport (U.value t) (vorticity Z.value t) x +
      scalarTransport (Z.value t) (planarCurl (U.value t)) x = 0)
    (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => planarSobolev m (Z.value s) (Z.slice_smooth s) (Z.periodic s))
      (-projectedMixed m (U.value t) (Z.value t) (U.slice_smooth t) (Z.slice_smooth t)
        (U.periodic t) (Z.periodic t)) t := by
  have hd := SmoothSobolevFamily.hasDerivAt_planarSobolev m Z.value Z.smooth Z.periodic t
  let Q := projectedMixedPhysical (U.value t) (Z.value t)
    (U.slice_smooth t) (Z.slice_smooth t) (U.periodic t) (Z.periodic t)
  let hQ := projectedMixedPhysical_contDiff (U.value t) (Z.value t)
    (U.slice_smooth t) (Z.slice_smooth t) (U.periodic t) (Z.periodic t)
  let hQp := projectedMixedPhysical_periodic (U.value t) (Z.value t)
    (U.slice_smooth t) (Z.slice_smooth t) (U.periodic t) (Z.periodic t)
  have he : timeDerivative Z.value t = fun x => (-1 : ℝ) • Q x := by
    funext x
    have h := congrFun (residual_zero_of_vorticity U Z hUd hZd c hm hvort t) x
    change timeDerivative Z.value t x + Q x = 0 at h
    simpa only [neg_one_smul] using eq_neg_of_add_eq_zero_left h
  have hs := planarSobolev_congr m _ _ (timeDerivative_contDiff Z.value Z.smooth t)
    (hQ.const_smul (-1 : ℝ)) (timeDerivative_periodic Z.value Z.smooth Z.periodic t)
    (fun x n => congrArg (fun y : Plane => (-1 : ℝ) • y) (hQp x n)) he
  rw [planarSobolev_smul m Q hQ hQp (-1), neg_one_smul,
    projectedMixedPhysical_planarSobolev] at hs
  rw [hs] at hd
  exact hd

end FlowAnalysis.LinearizedEulerReconstruction
