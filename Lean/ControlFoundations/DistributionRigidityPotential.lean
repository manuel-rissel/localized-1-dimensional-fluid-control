module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionRigidity
public import ControlFoundations.LocalSeeds
public import ControlFoundations.RigidCore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The stream function test for two translated vortices

The compact radial stream function is defined by integration in squared
radius. Integration by parts identifies its integral with minus one half
of the angular moment. Testing the quadratic distribution against the
curl of two translates then gives exactly eight times the quadratic
coefficient times the integral of the stream function.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionRigidity

open Set MeasureTheory FlowAnalysis KillingRigidity DistributionAffine2D DistributionVortex
open PhysicalStress PeriodicStationarity RigidCore VortexMoments LocalSeeds

variable {D : Set Plane} {R : ℝ}

/-- The seed coefficient is a function of squared radius. -/
def stream (R : ℝ) (p : Plane) : ℝ :=
  (-1/2:ℝ) * potential (Cutoff.seedCoefficient R) (R^2) p

theorem stream_formula (R : ℝ) (p : Plane) :
    stream R p = -(∫ t in Real.sqrt (p.1^2 + p.2^2)..R, t * Cutoff.seedCoefficient R (t^2)) := by
  have h := intervalIntegral.integral_comp_mul_deriv
    (a := Real.sqrt (p.1^2 + p.2^2)) (b := R) (f := fun t : ℝ => t^2)
    (f' := fun t => 2*t) (fun t _ => by simpa using hasDerivAt_pow 2 t)
    (by fun_prop) (Cutoff.seedCoefficient_contDiff R).continuous
  simp only [Function.comp_apply,Real.sq_sqrt (show 0 ≤ p.1^2 + p.2^2 by positivity)] at h
  unfold stream potential primitive
  rw [← h]
  simp_rw [show ∀ t : ℝ, Cutoff.seedCoefficient R (t^2) * (2*t) =
    2 * (t * Cutoff.seedCoefficient R (t^2)) from fun t => by ring]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem stream_outside (p : Plane) (hp : R^2 ≤ p.1^2 + p.2^2) : stream R p = 0 := by
  unfold stream potential
  rw [primitive_zero (fun _ ht => Cutoff.seedCoefficient_zero ht) hp,mul_zero]

theorem stream_smooth (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (stream R) :=
  contDiff_const.mul (potential_contDiff (Cutoff.seedCoefficient_contDiff R) _)

theorem stream_compact (hR : 0 < R) : HasCompactSupport (stream R) :=
  (potential_compact hR (fun _ ht => Cutoff.seedCoefficient_zero ht)).mul_left

theorem rotated_gradient_stream (R : ℝ) (p : Plane) :
    J (planarGradient (stream R) p) = Cutoff.smallW R p := by
  have hd := potential_contDiff (Cutoff.seedCoefficient_contDiff R) (R^2)
  have he : planarGradient (stream R) p =
      (-1/2:ℝ) • planarGradient (potential (Cutoff.seedCoefficient R) (R^2)) p :=
    Prod.ext (VortexTransport.directional_const_mul hd _ (1,0) p)
      (VortexTransport.directional_const_mul hd _ (0,1) p)
  rw [he,gradient_potential (Cutoff.seedCoefficient_contDiff R)]
  change J ((-1/2:ℝ) • (2:ℝ) • J (Cutoff.smallW R p)) = _
  apply Prod.ext <;> simp only [J_apply,Prod.smul_snd,Prod.smul_fst,smul_eq_mul] <;> ring

def streamTest (hR : 0 < R) : localTests (univ : Set Plane) :=
  testOfSmoothCompact (stream_smooth R) (stream_compact hR) (subset_univ _)

theorem angular_integral (hR : 0 < R) :
    (∫ p, angularDensity R p) = -2 * ∫ p, stream R p := by
  let φ := streamTest hR
  let O := (univ : Set Plane)
  have he : angularDensity R = fun p : Plane =>
      p.1 * (testDerivative O (1,0) φ : SchwartzMap Plane ℝ) p +
      p.2 * (testDerivative O (0,1) φ : SchwartzMap Plane ℝ) p := by
    funext p
    rw [angularDensity,← rotated_gradient_stream]
    change p.1 * fderiv ℝ (stream R) p (1,0) - p.2 * -fderiv ℝ (stream R) p (0,1) =
      p.1 * fderiv ℝ (stream R) p (1,0) + p.2 * fderiv ℝ (stream R) p (0,1)
    ring
  rw [he]
  refine (integral_add
    (integrable_linear_mul_test (ContinuousLinearMap.fst ℝ ℝ ℝ) (testDerivative O (1,0) φ))
    (integrable_linear_mul_test (ContinuousLinearMap.snd ℝ ℝ ℝ) (testDerivative O (0,1) φ))).trans ?_
  change xFunctional O (testDerivative O (1,0) φ) +
    yFunctional O (testDerivative O (0,1) φ) = -2 * integralFunctional O φ
  have hx := LinearMap.congr_fun (distributionDerivative_xFunctional O (1,0)) φ
  have hy := LinearMap.congr_fun (distributionDerivative_yFunctional O (0,1)) φ
  simp only [distributionDerivative_apply,one_smul] at hx hy
  linarith

theorem integral_stream_neg (hR : 0 < R) : (∫ p, stream R p) < 0 := by
  have h := angular_moment_pos hR
  rw [angular_integral hR] at h
  linarith

open TranslatedInteractions LocalMoments

/-- The coefficient c₂ multiplies the full squared radius, so the
distributional Hessian has diagonal entries 2 c₂. -/
theorem two_vortex_pairing (hR : 0 < R) (z w : Plane)
    (hz : tsupport (translate z (Cutoff.smallW R)) ⊆ D)
    (hw : tsupport (translate w (Cutoff.smallW R)) ⊆ D)
    (T : TestFunctional D) (a b c c₂ : ℝ)
    (hT : T = a • integralFunctional D + b • xFunctional D + c • yFunctional D +
      (2 * c₂) • moment D) :
    T (localCurl (seed hR z hz + seed hR w hw)) = 8 * c₂ * ∫ p, stream R p := by
  obtain ⟨hx,hy,_⟩ := pair_moments hR z w hz hw
  obtain ⟨h0,h1,h2⟩ := balanced_curl _ hx hy
  rw [hT]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,h0,h1,h2,moment_curl,
    angularMoment_add,seed_angularMoment,angular_integral hR,smul_eq_mul]
  ring

/-- The two-vortex test kills the isotropic quadratic part, with no
individual vortex test required. -/
theorem affine_of_two_vortices (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (T : TestFunctional D) (hm : ∀ h, T (mixed h) = 0)
    (hd : ∀ h, T (pureY h - pureX h) = 0) (hR : 0 < R) (z w : Plane)
    (hz : tsupport (translate z (Cutoff.smallW R)) ⊆ D)
    (hw : tsupport (translate w (Cutoff.smallW R)) ⊆ D)
    (hpair : T (localCurl (seed hR z hz + seed hR w hw)) = 0) :
    ∃ a b c : ℝ, T = a • integralFunctional D + b • xFunctional D + c • yFunctional D := by
  obtain ⟨a,b,c,k,hT⟩ := quadratic ho hc hn T hm hd
  have hp := two_vortex_pairing hR z w hz hw T a b c (k/2) (by
    rwa [show 2 * (k/2) = k by ring])
  rw [hpair] at hp
  have hk := (mul_eq_zero.mp hp.symm).resolve_right (ne_of_lt (integral_stream_neg hR))
  have hk0 : k = 0 := by linarith
  exact ⟨a,b,c,by simpa only [hk0,zero_smul,add_zero] using hT⟩

end ControlFoundations.DistributionRigidity
