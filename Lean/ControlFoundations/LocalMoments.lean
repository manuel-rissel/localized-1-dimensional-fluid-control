module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DistributionConnected
public import FlowAnalysis.Separation
public import FlowAnalysis.DistributionVortex

/-!
# Local vorticities with vanishing moments

The mixed second derivative and the difference of the pure second derivatives
determine the Hessian of an annihilator up to a constant scalar matrix. A
Laplacian test whose potential has nonzero integral determines its trace.
Hahn--Banach then gives every local test with vanishing mass and first moments.

The scalar tests are smooth compactly supported functions, and the linear
functionals act on that actual test space. No representation of a Sobolev dual
by distributions is needed for the separation argument below.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.LocalMoments
open FlowAnalysis.KillingRigidity FlowAnalysis.DistributionAffine2D
open FlowAnalysis.DistributionConnected

variable {D : Set (ℝ × ℝ)}

/-- The mixed derivative of a compactly supported test. -/
def mixed (h : localTests D) := testDerivative D (0, 1) (testDerivative D (1, 0) h)

/-- The second derivative in the first coordinate. -/
def pureX (h : localTests D) := testDerivative D (1, 0) (testDerivative D (1, 0) h)

/-- The second derivative in the second coordinate. -/
def pureY (h : localTests D) := testDerivative D (0, 1) (testDerivative D (0, 1) h)

/-- The derivative tests and one trace test characterize an affine functional
on every connected nonempty open set. -/
theorem affine_of_lens_tests (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (T : TestFunctional D)
    (hm : ∀ h, T (mixed h) = 0)
    (hd : ∀ h, T (pureY h - pureX h) = 0)
    (g : localTests D) (hg : integralFunctional D g ≠ 0)
    (ht : T (pureX g + pureY g) = 0) :
    ∃ a b c : ℝ, T = a • integralFunctional D + b • xFunctional D + c • yFunctional D := by
  have hxy : distributionDerivative (1, 0) (distributionDerivative (0, 1) T) = 0 := by
    ext h
    simpa only [mixed, distributionDerivative_apply, neg_neg, LinearMap.zero_apply] using hm h
  have hyx : distributionDerivative (0, 1) (distributionDerivative (1, 0) T) = 0 :=
    (distribution_derivatives_commute T _ _).trans hxy
  have he : distributionDerivative (0, 1) (distributionDerivative (0, 1) T) =
      distributionDerivative (1, 0) (distributionDerivative (1, 0) T) := by
    ext h
    simpa only [pureX, pureY, distributionDerivative_apply, neg_neg, map_sub, sub_eq_zero] using hd h
  have hx : distributionDerivative (1, 0)
      (distributionDerivative (1, 0) (distributionDerivative (1, 0) T)) = 0 := by
    rw [← he, distribution_derivatives_commute (distributionDerivative (0, 1) T),
        hxy, distributionDerivative_zero]
  have hy : distributionDerivative (0, 1)
      (distributionDerivative (1, 0) (distributionDerivative (1, 0) T)) = 0 := by
    rw [distribution_derivatives_commute (distributionDerivative (1, 0) T) (0, 1) (1, 0),
        hyx, distributionDerivative_zero]
  obtain ⟨k, hk⟩ := (gradient_eq_zero_iff_constant ho hc hn _).mp ⟨hx, hy⟩
  have heq := LinearMap.congr_fun he g
  have hkg := LinearMap.congr_fun hk g
  simp only [distributionDerivative_apply, neg_neg, LinearMap.smul_apply, smul_eq_mul] at heq hkg
  rw [map_add] at ht
  unfold pureX pureY at ht
  have hz : k * integralFunctional D g = 0 := by linarith
  have hk0 := (mul_eq_zero.mp hz).resolve_right hg
  rw [hk0, zero_smul] at hk
  apply (hessian_eq_zero_iff_affine ho hc hn T).mp
  intro i j
  fin_cases i <;> fin_cases j
  · exact hk
  · exact hxy
  · exact hyx
  · exact he.trans hk

/-- Vanishing mass and first moments, measured in the fixed planar chart. -/
def Balanced (h : localTests D) : Prop :=
  integralFunctional D h = 0 ∧ xFunctional D h = 0 ∧ yFunctional D h = 0

/-- Every balanced test belongs to a closed subspace containing the two
derivative families and one trace test. The map into the ambient normed
space is any linear realization of these scalar tests. -/
theorem balanced_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (A : localTests D →ₗ[ℝ] E) (V : Submodule ℝ E) (hV : IsClosed (V : Set E))
    (hm : ∀ h, A (mixed h) ∈ V)
    (hd : ∀ h, A (pureY h - pureX h) ∈ V)
    (g : localTests D) (hg : integralFunctional D g ≠ 0)
    (ht : A (pureX g + pureY g) ∈ V)
    (h : localTests D) (hh : Balanced h) : A h ∈ V := by
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish V hV _).mpr
  intro f hf
  let T := f.toLinearMap.comp A
  obtain ⟨a, b, c, he⟩ := affine_of_lens_tests ho hc hn T
    (fun k => hf _ (hm k)) (fun k => hf _ (hd k)) g hg (hf _ ht)
  change T h = 0
  rw [he]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hh.1, hh.2.1, hh.2.2,
    smul_zero, add_zero]

end ControlFoundations.LocalMoments

namespace ControlFoundations.LocalForcing
open FlowAnalysis.KillingRigidity FlowAnalysis.DistributionAffine2D
open FlowAnalysis.DistributionVortex

/-- Angular moment of an actual local vector test in the fixed chart. -/
def angularMoment {D : Set (ℝ × ℝ)} (v : VectorTests D) : ℝ :=
  xFunctional D v.2 - yFunctional D v.1

/-- The seed need not be a single vortex. Its mean and angular moment are
the only quantities needed to eliminate the rotational part of a local
Killing field. In particular, a sum of two translated vortices is permitted. -/
theorem annihilator_factors_through_means {D : Set (ℝ × ℝ)}
    (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (L : VectorTests D →ₗ[ℝ] ℝ)
    (hXX : ∀ h, L (stressXX D h) = 0)
    (hYY : ∀ h, L (stressYY D h) = 0)
    (hXY : ∀ h, L (stressXY D h) = 0)
    (W : VectorTests D)
    (hW0 : integralFunctional D W.1 = 0)
    (hW1 : integralFunctional D W.2 = 0)
    (hWa : angularMoment W ≠ 0) (hW : L W = 0) :
    ∃ a b : ℝ, ∀ v : VectorTests D,
      L v = a * integralFunctional D v.1 + b * integralFunctional D v.2 := by
  obtain ⟨a, b, w, h0, h1⟩ :=
    FlowAnalysis.DistributionConnectedKilling.killing_functional_representation
      ho hc hn (componentFunctionals L)
      (strain_zero_of_stress_annihilation L hXX hYY hXY)
  have formula (v : VectorTests D) :
      L v = a * integralFunctional D v.1 + b * integralFunctional D v.2 +
        w * angularMoment v := by
    rw [scalar_pair_eq_components, h0, h1]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, angularMoment]
    ring
  have hw : w = 0 := by
    have h := formula W
    rw [hW, hW0, hW1, mul_zero, mul_zero, zero_add, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hWa
  refine ⟨a, b, fun v => ?_⟩
  simpa only [hw, zero_mul, add_zero] using formula v

/-- Closed-subspace local universality with an arbitrary mean-free seed
of nonzero angular moment. The ambient map may be the genuine periodization
and Leray projection into any Sobolev space. -/
theorem zero_mean_image_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set (ℝ × ℝ)} (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (F : VectorTests D →ₗ[ℝ] X) (M : Submodule ℝ X) (hM : IsClosed (M : Set X))
    (hXX : ∀ h, F (stressXX D h) ∈ M)
    (hYY : ∀ h, F (stressYY D h) ∈ M)
    (hXY : ∀ h, F (stressXY D h) ∈ M)
    (W : VectorTests D)
    (hW0 : integralFunctional D W.1 = 0)
    (hW1 : integralFunctional D W.2 = 0)
    (hWa : angularMoment W ≠ 0) (hW : F W ∈ M)
    (v : VectorTests D)
    (hv0 : integralFunctional D v.1 = 0)
    (hv1 : integralFunctional D v.2 = 0) : F v ∈ M := by
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish M hM (F v)).mpr
  intro l hl
  obtain ⟨a, b, hf⟩ := annihilator_factors_through_means ho hc hn
    (l.toLinearMap.comp F) (fun h => hl _ (hXX h)) (fun h => hl _ (hYY h))
    (fun h => hl _ (hXY h)) W hW0 hW1 hWa (hl _ hW)
  change (l.toLinearMap.comp F) v = 0
  rw [hf, hv0, hv1, mul_zero, mul_zero, add_zero]

end ControlFoundations.LocalForcing
