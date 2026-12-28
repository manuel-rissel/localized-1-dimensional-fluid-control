module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionRigidityLens

/-!
# Projected divergence of an arbitrary symmetric local stress

The three entries of the stress may be chosen independently. Curl
eliminates the isotropic part, leaving two scalar generators. Hence
the vertical and diagonal limiting lenses suffice.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set FlowAnalysis RealSmoothSobolev TorusSobolev
open KillingRigidity DistributionVortex DistributionAffine2D
open LocalMoments DistributionRigidity LensRotation

attribute [local irreducible] TorusSobolev.HasOrder

variable {D : Set (ℝ × ℝ)} {m : ℕ} {A : Submodule ℝ (Sobolev (m : ℝ))}

/-- Divergence of the symmetric matrix with entries f, g, g, h. -/
def stressDiv (f g h : localTests D) : VectorTests D :=
  (testDerivative D (1,0) f + testDerivative D (0,1) g,
   testDerivative D (1,0) g + testDerivative D (0,1) h)

theorem stressDiv_curl (f g h : localTests D) :
    localCurl (stressDiv f g h) = mixed (h-f) - (pureY g - pureX g) := by
  simp only [localCurl,stressDiv,mixed,pureX,pureY,map_add,map_sub]
  rw [test_derivatives_commute D h (1,0) (0,1)]
  abel

theorem symmetric_stresses_of_two_limits
    (hv : ∀ φ : localTests D,
      SobolevLocalForcing.forcing m D (stress (spanningRotation .ee) φ) ∈ A)
    (hd : ∀ φ : localTests D,
      SobolevLocalForcing.forcing m D (stress (spanningRotation .ne) φ) ∈ A)
    (f g h : localTests D) :
    SobolevLocalForcing.forcing m D (stressDiv f g h) ∈ A := by
  have hx : integralFunctional D (stressDiv f g h).1 = 0 := by
    simp only [stressDiv,map_add,DistributionAffine2D.integral_testDerivative_eq_zero,add_zero]
  have hy : integralFunctional D (stressDiv f g h).2 = 0 := by
    simp only [stressDiv,map_add,DistributionAffine2D.integral_testDerivative_eq_zero,add_zero]
  rw [← velocity_of_curl m _ hx hy,stressDiv_curl,map_sub,map_sub,map_sub]
  exact A.sub_mem (mixed_mem _ (hv (h-f))) (difference_mem _ (hd g))

end ControlFoundations.ScalarForcing
