module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionRigidityScalar

/-!
# Local vorticity generation from the lens stresses and one vortex

The periodized local curl is the vorticity of the projected vector test.
In the mean-free case Biot–Savart therefore recovers the entire projected
field, so its adjoint pairs directly with the scalar test. The two stress
identities and one vortex imply local affine rigidity of this adjoint.
Separation gives all smooth local vorticities of zero mass and first moments.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionRigidity

open Set MeasureTheory FlowAnalysis KillingRigidity DistributionAffine2D DistributionVortex
open LocalMoments RealSmoothSobolev PhysicalMean PhysicalMeanZeroDensity TorusSobolev
open LocalTorusForcing DistributionAffine AdjointScalar

attribute [local irreducible] TorusSobolev.HasOrder

variable {D : Set Plane}

def vector (v : VectorTests D) : SmoothField :=
  ⟨fun p => ((per D v.1 : Plane → ℝ) p, (per D v.2 : Plane → ℝ) p),
    (per D v.1).property.1.prodMk (per D v.2).property.1,
    fun p n => Prod.ext ((per D v.1).property.2 p n) ((per D v.2).property.2 p n)⟩

theorem vector_curl (v : VectorTests D) :
    curl (vector v) = per D (localCurl v) := by
  apply Subtype.ext
  funext p
  rw [localCurl,map_sub,Submodule.coe_sub,Pi.sub_apply,per_apply,per_apply,
    LensLocalForcing.periodizedTest_derivative,LensLocalForcing.periodizedTest_derivative]
  rfl

theorem vector_mean (v : VectorTests D) :
    physicalMean (vector v) = (integralFunctional D v.1,integralFunctional D v.2) := by
  apply Prod.ext
  · exact (physicalMean_fst _ (smooth (vector v)).continuous).trans (per_mean D v.1)
  · exact (physicalMean_snd _ (smooth (vector v)).continuous).trans (per_mean D v.2)

theorem vector_projection (m : ℕ) (v : VectorTests D) :
    projection (m:ℝ) (realize m (vector v)) = SobolevLocalForcing.forcing m D v := by
  have he : SobolevLocalForcing.smoothVector D v =
      SobolevLens.ofPeriodicPlanar (vector v) (smooth _) (periodic _) := by
    funext i
    apply Subtype.ext
    ext q
    obtain ⟨p,rfl⟩ := toTorus_surjective q
    fin_cases i <;> rfl
  change _ = projection (m : ℝ) (SobolevLocalForcing.unprojected m D v)
  rw [SobolevLocalForcing.unprojected_eq_ofSmoothVector,he]
  rfl

theorem velocity_of_curl (m : ℕ) (v : VectorTests D)
    (hv₀ : integralFunctional D v.1 = 0) (hv₁ : integralFunctional D v.2 = 0) :
    realize m (velocity (per D (localCurl v))) = SobolevLocalForcing.forcing m D v := by
  rw [← vector_curl,velocity_curl,correctedField,vector_mean,hv₀,hv₁,
    show ((0:ℝ), (0:ℝ)) = 0 from rfl,map_zero,sub_zero,realize_lerayField,vector_projection]

/-- Only two independent curl identities are needed for scalar rigidity. -/
theorem annihilator_affine (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (m : ℕ) (L : Sobolev (m:ℝ) →L[ℝ] ℝ)
    (hXX : ∀ h, L (SobolevLocalForcing.forcing m D (stressXX D h)) = 0)
    (hXY : ∀ h, L (SobolevLocalForcing.forcing m D (stressXY D h)) = 0)
    (W : VectorTests D) (hW₀ : integralFunctional D W.1 = 0)
    (hW₁ : integralFunctional D W.2 = 0) (hWa : LocalForcing.angularMoment W ≠ 0)
    (hW : L (SobolevLocalForcing.forcing m D W) = 0) :
    ∃ a b c : ℝ, (psi m L).comp (per D) =
      a • integralFunctional D + b • xFunctional D + c • yFunctional D := by
  let T := (psi m L).comp (per D)
  have hz (v : VectorTests D)
      (hm : integralFunctional D v.1 = 0 ∧ integralFunctional D v.2 = 0)
      (ha : L (SobolevLocalForcing.forcing m D v) = 0) : T (localCurl v) = 0 := by
    change L (realize m (velocity (per D (localCurl v)))) = 0
    rw [velocity_of_curl m v hm.1 hm.2,ha]
  have hm (φ : localTests D) : T (mixed φ) = 0 := by
    have h := hz _ (stressXX_component_integrals_zero D φ) (hXX φ)
    simpa only [localCurl,stressXX,map_zero,zero_sub,map_neg,neg_eq_zero,mixed] using h
  have hd (φ : localTests D) : T (pureY φ - pureX φ) = 0 := by
    have h := hz _ (stressXY_component_integrals_zero D φ) (hXY φ)
    change T (pureX φ - pureY φ) = 0 at h
    rw [← neg_sub,map_neg,h,neg_zero]
  exact affine_of_seed ho hc hn T hm hd W hW₀ hW₁ hWa (hz W ⟨hW₀,hW₁⟩ hW)

/-- Local vorticities with zero total mass and first moments generate
velocities in the closed space containing the projected stresses and seed. -/
theorem balanced_mem (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (m : ℕ) (M : Submodule ℝ (Sobolev (m:ℝ))) (hM : IsClosed (M : Set (Sobolev (m:ℝ))))
    (hXX : ∀ h, SobolevLocalForcing.forcing m D (stressXX D h) ∈ M)
    (hXY : ∀ h, SobolevLocalForcing.forcing m D (stressXY D h) ∈ M)
    (W : VectorTests D) (hW₀ : integralFunctional D W.1 = 0)
    (hW₁ : integralFunctional D W.2 = 0) (hWa : LocalForcing.angularMoment W ≠ 0)
    (hW : SobolevLocalForcing.forcing m D W ∈ M)
    (φ : localTests D) (hφ : LocalMoments.Balanced φ) :
    realize m (velocity (per D φ)) ∈ M := by
  apply (Separation.mem_iff_all_annihilators_vanish M hM _).mpr
  intro L hL
  obtain ⟨a,b,c,he⟩ := annihilator_affine ho hc hn m L
    (fun h => hL _ (hXX h)) (fun h => hL _ (hXY h)) W hW₀ hW₁ hWa (hL _ hW)
  change (psi m L).comp (per D) φ = 0
  rw [he]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,hφ.1,hφ.2.1,hφ.2.2,smul_zero,add_zero]

/-- A zero-mean vector test has balanced curl. The yy stress is redundant
because its curl is the negative of the xx stress curl. -/
theorem zero_mean_image_mem (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (m : ℕ) (M : Submodule ℝ (Sobolev (m:ℝ))) (hM : IsClosed (M : Set (Sobolev (m:ℝ))))
    (hXX : ∀ h, SobolevLocalForcing.forcing m D (stressXX D h) ∈ M)
    (_hYY : ∀ h, SobolevLocalForcing.forcing m D (stressYY D h) ∈ M)
    (hXY : ∀ h, SobolevLocalForcing.forcing m D (stressXY D h) ∈ M)
    (W : VectorTests D) (hW₀ : integralFunctional D W.1 = 0)
    (hW₁ : integralFunctional D W.2 = 0) (hWa : LocalForcing.angularMoment W ≠ 0)
    (hW : SobolevLocalForcing.forcing m D W ∈ M)
    (v : VectorTests D) (hv₀ : integralFunctional D v.1 = 0)
    (hv₁ : integralFunctional D v.2 = 0) : SobolevLocalForcing.forcing m D v ∈ M := by
  rw [← velocity_of_curl m v hv₀ hv₁]
  exact balanced_mem ho hc hn m M hM hXX hXY W hW₀ hW₁ hWa hW _ (balanced_curl v hv₀ hv₁)

end ControlFoundations.DistributionRigidity
