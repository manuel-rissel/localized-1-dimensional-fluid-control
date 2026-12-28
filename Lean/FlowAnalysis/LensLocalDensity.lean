module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LensRotation
public import FlowAnalysis.SobolevLocalForcing
public import FlowAnalysis.LensLocalForcing

@[expose] public section

/-!
# Three actual lens orientations imply local zero-mean density

The three concrete rotated limiting stresses span every symmetric planar
stress.  Their actual local divergences therefore generate the three stress
families required by the proved local Hahn--Banach universality theorem.
The eventual application below uses membership of actual projected lens
fields and closedness, rather than assuming membership of the three basis
stress families.  Dynamic generation of the lens fields remains explicit.
-/

noncomputable section

namespace FlowAnalysis.LensLocalDensity

open Set Filter MeasureTheory
open KillingRigidity DistributionAffine2D DistributionVortex
open TorusFourier TorusSobolev LensRotation
open scoped Topology

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

/-- Linearity in the three entries of a constant symmetric stress, with its
actual divergence acting on a fixed genuine scalar test. -/
def stressMap (O : Set Plane) (φ : localTests O) : (Entry → ℝ) →ₗ[ℝ] VectorTests O where
  toFun S := S .nn • stressXX O φ + S .ne • stressXY O φ + S .ee • stressYY O φ
  map_add' S T := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' c S := by
    simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]

theorem stressMap_apply (O : Set Plane) (φ : localTests O) (S : Entry → ℝ) :
    stressMap O φ S = symmetricStressDivergence O (S .nn) (S .ne) (S .ee) φ :=
  (symmetricStressDivergence_decomposition O _ _ _ φ).symm

section Algebra

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The actual three oriented limiting masses suffice for every symmetric
stress divergence.  Only algebraic linearity is needed for this implication. -/
theorem symmetricStress_mem_of_three_limits {O : Set Plane}
    (F : VectorTests O →ₗ[ℝ] X) (M : Submodule ℝ X) (φ : localTests O)
    (hlimit : ∀ e : Entry,
      F (symmetricStressDivergence O (limitMass (spanningRotation e) .nn)
        (limitMass (spanningRotation e) .ne) (limitMass (spanningRotation e) .ee) φ) ∈ M)
    (S : Entry → ℝ) :
    F (symmetricStressDivergence O (S .nn) (S .ne) (S .ee) φ) ∈ M := by
  have hm (e : Entry) : F (stressMap O φ (limitMass (spanningRotation e))) ∈ M := by
    simpa only [stressMap_apply] using hlimit e
  rw [← stressMap_apply]
  have heq := congrArg (fun T : Entry → ℝ => F (stressMap O φ T)) (three_direction_spanning S)
  simp only [map_add, map_smul] at heq
  rw [heq]
  exact M.add_mem
    (M.add_mem (M.smul_mem _ (hm .nn)) (M.smul_mem _ (hm .ee)))
    (M.smul_mem _ (hm .ne))

theorem stressXX_mem_of_three_limits {O : Set Plane}
    (F : VectorTests O →ₗ[ℝ] X) (M : Submodule ℝ X) (φ : localTests O)
    (hlimit : ∀ e : Entry,
      F (symmetricStressDivergence O (limitMass (spanningRotation e) .nn)
        (limitMass (spanningRotation e) .ne) (limitMass (spanningRotation e) .ee) φ) ∈ M) :
    F (stressXX O φ) ∈ M := by
  have h := symmetricStress_mem_of_three_limits F M φ hlimit
    (fun e => match e with | .nn => 1 | .ne => 0 | .ee => 0)
  simpa only [symmetricStressDivergence_decomposition, one_smul, zero_smul, add_zero] using h

theorem stressYY_mem_of_three_limits {O : Set Plane}
    (F : VectorTests O →ₗ[ℝ] X) (M : Submodule ℝ X) (φ : localTests O)
    (hlimit : ∀ e : Entry,
      F (symmetricStressDivergence O (limitMass (spanningRotation e) .nn)
        (limitMass (spanningRotation e) .ne) (limitMass (spanningRotation e) .ee) φ) ∈ M) :
    F (stressYY O φ) ∈ M := by
  have h := symmetricStress_mem_of_three_limits F M φ hlimit
    (fun e => match e with | .nn => 0 | .ne => 0 | .ee => 1)
  simpa only [symmetricStressDivergence_decomposition, one_smul, zero_smul, zero_add] using h

theorem stressXY_mem_of_three_limits {O : Set Plane}
    (F : VectorTests O →ₗ[ℝ] X) (M : Submodule ℝ X) (φ : localTests O)
    (hlimit : ∀ e : Entry,
      F (symmetricStressDivergence O (limitMass (spanningRotation e) .nn)
        (limitMass (spanningRotation e) .ne) (limitMass (spanningRotation e) .ee) φ) ∈ M) :
    F (stressXY O φ) ∈ M := by
  have h := symmetricStress_mem_of_three_limits F M φ hlimit
    (fun e => match e with | .nn => 0 | .ne => 1 | .ee => 0)
  simpa only [symmetricStressDivergence_decomposition, one_smul, zero_smul, zero_add, add_zero] using h

end Algebra

/-- Local zero-mean universality with only the three concrete oriented limit
families and the seed vortex as generator hypotheses. -/
theorem zero_mean_image_mem_of_three_limits {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (F : VectorTests O →ₗ[ℝ] X)
    (M : Submodule ℝ X) (hM : IsClosed (M : Set X))
    (hlimit : ∀ e : Entry, ∀ φ : localTests O,
      F (symmetricStressDivergence O (limitMass (spanningRotation e) .nn)
        (limitMass (spanningRotation e) .ne) (limitMass (spanningRotation e) .ee) φ) ∈ M)
    (hseed : F (seedVortexTest R hR hs) ∈ M)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) : F v ∈ M :=
  LocalUniversality.zero_mean_image_mem hO hconn hR hs F M hM
    (fun φ => stressXX_mem_of_three_limits F M φ (fun e => hlimit e φ))
    (fun φ => stressYY_mem_of_three_limits F M φ (fun e => hlimit e φ))
    (fun φ => stressXY_mem_of_three_limits F M φ (fun e => hlimit e φ))
    hseed v hv₀ hv₁

/-- Membership of the three actual projected lens families, together with
the seed vortex, yields every actual projected local mean-zero force in the
genuine Sobolev space.  The stress-family hypotheses have been discharged.

The seed radius `R` and lens radius `ρ` are independent.  The parameter
filter must be nontrivial; no existence of a realizing Navier--Stokes control
is encoded by the membership hypothesis `hLens`. -/
theorem projected_zero_mean_test_mem_of_lens (m : ℕ) {O : Set Plane} {R ρ : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < ρ / 4) (hηlim : Tendsto η l (𝓝 0))
    (M : Submodule ℝ (Sobolev (m : ℝ))) (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hLens : ∀ e : Entry, ∀ φ : localTests O, ∀ i,
      SobolevLens.projectedLens m (spanningRotation e) hρ (η i) φ.property.1
        ((φ : SchwartzMap Plane ℝ).smooth ⊤) ∈ M)
    (hseed : SobolevLocalForcing.forcing m O (seedVortexTest R hR hs) ∈ M)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) : SobolevLocalForcing.forcing m O v ∈ M := by
  apply zero_mean_image_mem_of_three_limits hO hconn hR hs
    (SobolevLocalForcing.forcing m O) M hM ?_ hseed v hv₀ hv₁
  intro e φ
  exact LensLocalForcing.limitStress_mem m (spanningRotation e) O hρ
    hadmissible hηlim M hM φ (hLens e φ)

/-- The same conclusion with the physical vector integral as its mean
condition, rather than separate component equations. -/
theorem projected_zero_integral_test_mem_of_lens (m : ℕ) {O : Set Plane} {R ρ : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < ρ / 4) (hηlim : Tendsto η l (𝓝 0))
    (M : Submodule ℝ (Sobolev (m : ℝ))) (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hLens : ∀ e : Entry, ∀ φ : localTests O, ∀ i,
      SobolevLens.projectedLens m (spanningRotation e) hρ (η i) φ.property.1
        ((φ : SchwartzMap Plane ℝ).smooth ⊤) ∈ M)
    (hseed : SobolevLocalForcing.forcing m O (seedVortexTest R hR hs) ∈ M)
    (v : VectorTests O) (hv : (∫ p, vectorField v p) = 0) :
    SobolevLocalForcing.forcing m O v ∈ M := by
  obtain ⟨hv₀, hv₁⟩ := (zero_integral_iff_component_integrals_zero v).mp hv
  exact projected_zero_mean_test_mem_of_lens m hO hconn hR hs hρ
    hadmissible hηlim M hM hLens hseed v hv₀ hv₁

/-- A raw smooth compactly supported mean-zero force is included by its
actual two components.  This is the final static local density implication;
the dynamic generation of the lens family remains the explicit input. -/
theorem smooth_zero_integral_image_mem_of_lens (m : ℕ) {O : Set Plane} {R ρ : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < ρ / 4) (hηlim : Tendsto η l (𝓝 0))
    (M : Submodule ℝ (Sobolev (m : ℝ))) (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hLens : ∀ e : Entry, ∀ φ : localTests O, ∀ i,
      SobolevLens.projectedLens m (spanningRotation e) hρ (η i) φ.property.1
        ((φ : SchwartzMap Plane ℝ).smooth ⊤) ∈ M)
    (hseed : SobolevLocalForcing.forcing m O (seedVortexTest R hR hs) ∈ M)
    (f : Plane → Plane) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (hfs : tsupport f ⊆ O) (hzero : (∫ p, f p) = 0) :
    SobolevLocalForcing.forcing m O (vectorTestOfSmoothCompact hf hc hfs) ∈ M := by
  apply projected_zero_integral_test_mem_of_lens m hO hconn hR hs hρ
    hadmissible hηlim M hM hLens hseed
  simpa only [vectorField_vectorTestOfSmoothCompact] using hzero

end FlowAnalysis.LensLocalDensity
