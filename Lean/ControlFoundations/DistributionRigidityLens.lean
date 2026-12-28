module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionRigidity

/-!
# Two lens directions suffice for the scalar Hessian tests

The negative rank-one limiting stress has curl
  (e₁² - e₂²) ∂₁₂ h + e₁ e₂ (∂₂₂ - ∂₁₁) h
for tangent e. A vertical tangent and a diagonal tangent give precisely
the two scalar generators. The sign of the diagonal test switches under
reflection of the direction.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionRigidity

open Set MeasureTheory FlowAnalysis KillingRigidity DistributionAffine2D DistributionVortex
open LocalMoments RealSmoothSobolev TorusSobolev DistributionAffine AdjointScalar LensRotation

attribute [local irreducible] TorusSobolev.HasOrder

variable {D : Set Plane} {m : ℕ} {M : Submodule ℝ (Sobolev (m:ℝ))}

def stress (u : Circle) (φ : localTests D) : VectorTests D :=
  symmetricStressDivergence D (limitMass u .nn) (limitMass u .ne) (limitMass u .ee) φ

theorem stress_mean (u : Circle) (φ : localTests D) :
    integralFunctional D (stress u φ).1 = 0 ∧ integralFunctional D (stress u φ).2 = 0 := by
  simp only [stress,symmetricStressDivergence,map_add,map_smul,
    DistributionAffine2D.integral_testDerivative_eq_zero,
    smul_zero,add_zero,and_self]

theorem stress_curl (u : Circle) (φ : localTests D) :
    localCurl (stress u φ) = ((tangent u).1^2 - (tangent u).2^2) • mixed φ +
      ((tangent u).1 * (tangent u).2) • (pureY φ - pureX φ) := by
  simp only [stress,localCurl,symmetricStressDivergence,limitMass_eq_negativeRankOne,
    negativeRankOne,map_add,map_smul,mixed,pureX,pureY]
  rw [test_derivatives_commute D φ (1,0) (0,1)]
  module

theorem vertical_curl (φ : localTests D) :
    localCurl (stress (spanningRotation .ee) φ) = -mixed φ := by
  rw [stress_curl,spanningRotation_tangent]
  simp [spanningDirection]

theorem diagonal_curl (φ : localTests D) :
    localCurl (stress (spanningRotation .ne) φ) = (1/2:ℝ) • (pureY φ - pureX φ) := by
  have h : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1/2:ℝ) := by
    rw [div_mul_div_comm,one_mul,← sq,Real.sq_sqrt (by norm_num)]
  rw [stress_curl,spanningRotation_tangent]
  simp only [spanningDirection,sub_self,zero_smul,zero_add,h]

theorem mixed_mem (φ : localTests D)
    (h : SobolevLocalForcing.forcing m D (stress (spanningRotation .ee) φ) ∈ M) :
    realize m (velocity (per D (mixed φ))) ∈ M := by
  obtain ⟨hx,hy⟩ := stress_mean (spanningRotation .ee) φ
  rw [← velocity_of_curl m _ hx hy,vertical_curl,map_neg,map_neg,map_neg] at h
  exact M.neg_mem_iff.mp h

theorem difference_mem (φ : localTests D)
    (h : SobolevLocalForcing.forcing m D (stress (spanningRotation .ne) φ) ∈ M) :
    realize m (velocity (per D (pureY φ - pureX φ))) ∈ M := by
  obtain ⟨hx,hy⟩ := stress_mean (spanningRotation .ne) φ
  rw [← velocity_of_curl m _ hx hy,diagonal_curl,map_smul,map_smul,map_smul] at h
  have ht := M.smul_mem (2:ℝ) h
  rw [smul_smul,show 2*(1/2:ℝ) = 1 by norm_num,one_smul] at ht
  exact ht

/-- Local generation with just two actual rotated limiting masses. -/
theorem balanced_of_two_limits (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (m : ℕ) (M : Submodule ℝ (Sobolev (m:ℝ))) (hM : IsClosed (M : Set (Sobolev (m:ℝ))))
    (h₁ : ∀ h, SobolevLocalForcing.forcing m D (stress (spanningRotation .ee) h) ∈ M)
    (h₂ : ∀ h, SobolevLocalForcing.forcing m D (stress (spanningRotation .ne) h) ∈ M)
    (W : VectorTests D) (hW₀ : integralFunctional D W.1 = 0)
    (hW₁ : integralFunctional D W.2 = 0) (hWa : LocalForcing.angularMoment W ≠ 0)
    (hW : SobolevLocalForcing.forcing m D W ∈ M)
    (φ : localTests D) (hφ : LocalMoments.Balanced φ) :
    realize m (velocity (per D φ)) ∈ M := by
  apply (Separation.mem_iff_all_annihilators_vanish M hM _).mpr
  intro L hL
  rw [← velocity_of_curl m W hW₀ hW₁] at hW
  obtain ⟨a,b,c,he⟩ := affine_of_seed ho hc hn ((psi m L).comp (per D))
    (fun h => hL _ (mixed_mem h (h₁ h))) (fun h => hL _ (difference_mem h (h₂ h)))
    W hW₀ hW₁ hWa (hL _ hW)
  change (psi m L).comp (per D) φ = 0
  rw [he]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,hφ.1,hφ.2.1,hφ.2.2,smul_zero,add_zero]

theorem zero_mean_image_of_two_limits (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (m : ℕ) (M : Submodule ℝ (Sobolev (m:ℝ))) (hM : IsClosed (M : Set (Sobolev (m:ℝ))))
    (h₁ : ∀ h, SobolevLocalForcing.forcing m D (stress (spanningRotation .ee) h) ∈ M)
    (h₂ : ∀ h, SobolevLocalForcing.forcing m D (stress (spanningRotation .ne) h) ∈ M)
    (W : VectorTests D) (hW₀ : integralFunctional D W.1 = 0)
    (hW₁ : integralFunctional D W.2 = 0) (hWa : LocalForcing.angularMoment W ≠ 0)
    (hW : SobolevLocalForcing.forcing m D W ∈ M)
    (v : VectorTests D) (hv₀ : integralFunctional D v.1 = 0)
    (hv₁ : integralFunctional D v.2 = 0) : SobolevLocalForcing.forcing m D v ∈ M := by
  rw [← velocity_of_curl m v hv₀ hv₁]
  exact balanced_of_two_limits ho hc hn m M hM h₁ h₂ W hW₀ hW₁ hWa hW _ (balanced_curl v hv₀ hv₁)

end ControlFoundations.DistributionRigidity
