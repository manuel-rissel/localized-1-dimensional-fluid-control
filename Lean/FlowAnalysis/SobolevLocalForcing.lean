module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothSobolev
public import FlowAnalysis.TorusMean

@[expose] public section

/-!
# Concrete localized forcing and universality in every nonnegative integer Sobolev order

The actual periodized local tests have smooth pullbacks to the plane. Their
proved Fourier differentiation identities therefore place them in the genuine
weighted Sobolev function space, at every natural order. The map below is real
linear and its underlying L² field is exactly the constructed local
forcing map. It is not a separately chosen representative or an assumed lift.

Actual mean transport, actual almost-everywhere realness, the spectral
solenoidality condition, and the local Hahn--Banach universality theorem
hold for this concrete map in its actual Sobolev norm topology. The indexed
stress families are still the full scalar-test families; their dynamic
generation from finitely many Navier--Stokes actuators is a separate statement.
-/

noncomputable section

namespace FlowAnalysis.SobolevLocalForcing

open Set MeasureTheory KillingRigidity DistributionAffine2D DistributionVortex
open TorusFourier FourierLeray TorusSobolev TorusSmooth
open scoped Topology ENNReal

abbrev Plane := ℝ × ℝ

/-- A genuine local scalar test, with actual smoothness after quotient pullback. -/
def smoothTest (O : Set Plane) (φ : localTests O) : SmoothScalar :=
  ⟨⟨fun q => (LocalTorusForcing.periodizedTest O φ q : ℂ),
    Complex.continuous_ofReal.comp (LocalTorusForcing.periodizedTest O φ).continuous⟩,
    Complex.ofRealCLM.contDiff.comp
      (Periodization.contDiff_periodize (by norm_num : (0 : ℝ) < 1) φ.property.1
        ((φ : SchwartzMap Plane ℝ).smooth ⊤))⟩

@[simp] theorem smoothTest_apply (O : Set Plane) (φ : localTests O) (q : Torus) :
    (smoothTest O φ).val q = (LocalTorusForcing.periodizedTest O φ q : ℂ) := rfl

@[simp] theorem smoothTest_pullback (O : Set Plane) (φ : localTests O) (p : Plane) :
    pullback (smoothTest O φ).val p =
      (Periodization.periodize 1 (φ : SchwartzMap Plane ℝ) p : ℂ) := rfl

/-- Both components are actual smooth quotient functions. -/
def smoothVector (O : Set Plane) (v : VectorTests O) : SmoothVector :=
  ![smoothTest O v.1, smoothTest O v.2]

theorem vectorContinuous_smoothVector (O : Set Plane) (v : VectorTests O) :
    vectorContinuous (smoothVector O v) = LocalTorusForcing.continuousVector O v := by
  ext q i
  fin_cases i <;> rfl

theorem vectorL2_smoothVector (O : Set Plane) (v : VectorTests O) :
    vectorL2 (smoothVector O v) = LocalTorusForcing.unprojectedForcing O v := by
  rw [vectorL2, vectorContinuous_smoothVector]
  rfl

/-- Membership is obtained from actual smooth derivatives and their proved
Fourier coefficient laws, not supplied as an assumption on local tests. -/
theorem unprojected_hasOrder (m : ℕ) (O : Set Plane) (v : VectorTests O) :
    HasOrder (m : ℝ) (LocalTorusForcing.unprojectedForcing O v) := by
  rw [← vectorL2_smoothVector]
  exact SmoothSobolev.vectorL2_hasOrder m (smoothVector O v)

/-- The actual unprojected local force, bundled into its proved Sobolev space. -/
def unprojected (m : ℕ) (O : Set Plane) : VectorTests O →ₗ[ℝ] Sobolev (m : ℝ) where
  toFun v := ⟨LocalTorusForcing.unprojectedForcing O v, unprojected_hasOrder m O v⟩
  map_add' v w := by
    apply Subtype.ext
    exact (LocalTorusForcing.unprojectedForcing O).map_add v w
  map_smul' c v := by
    apply Subtype.ext
    exact (LocalTorusForcing.unprojectedForcing O).map_smul c v

@[simp] theorem unprojected_underlying (m : ℕ) (O : Set Plane) (v : VectorTests O) :
    (unprojected m O v).1 = LocalTorusForcing.unprojectedForcing O v := rfl

theorem unprojected_eq_ofSmoothVector (m : ℕ) (O : Set Plane) (v : VectorTests O) :
    unprojected m O v = SmoothSobolev.ofSmoothVector m (smoothVector O v) := by
  apply Subtype.ext
  exact (vectorL2_smoothVector O v).symm

/-- The concrete projected force as a real-linear map into the actual
Fourier Sobolev function space of nonnegative integer order. -/
def forcing (m : ℕ) (O : Set Plane) : VectorTests O →ₗ[ℝ] Sobolev (m : ℝ) :=
  ((projection (m : ℝ)).restrictScalars ℝ).toLinearMap.comp (unprojected m O)

/-- The underlying field is exactly the torus L² construction. -/
@[simp] theorem forcing_underlying (m : ℕ) (O : Set Plane) (v : VectorTests O) :
    (forcing m O v).1 = LocalTorusForcing.forcing O v := rfl

/-- The actual Bochner mean is the embedded planar component integral. -/
theorem forcing_mean (m : ℕ) (O : Set Plane) (v : VectorTests O) :
    mean (forcing m O v).1 = WithLp.toLp 2
      ![(integralFunctional O v.1 : ℂ), (integralFunctional O v.2 : ℂ)] :=
  TorusMean.forcing_mean v

theorem forcing_mean_zero (m : ℕ) (O : Set Plane) (v : VectorTests O)
    (hv₀ : integralFunctional O v.1 = 0) (hv₁ : integralFunctional O v.2 = 0) :
    mean (forcing m O v).1 = 0 := TorusMean.forcing_mean_zero v hv₀ hv₁

theorem forcing_mean_zero_of_integral_zero (m : ℕ) (O : Set Plane) (v : VectorTests O)
    (hv : (∫ p, vectorField v p) = 0) : mean (forcing m O v).1 = 0 :=
  TorusMean.forcing_mean_zero_of_integral_zero v hv

/-- Realness is asserted for actual almost-everywhere function values. -/
theorem forcing_real (m : ℕ) (O : Set Plane) (v : VectorTests O) :
    TorusReal.IsReal (forcing m O v).1 := LocalTorusForcing.forcing_real O v

/-- This is the proved spectral divergence constraint on the actual field;
its identification with weak divergence is a separate theorem. -/
theorem forcing_spectral_divergence (m : ℕ) (O : Set Plane) (v : VectorTests O)
    (k : Frequency) : frequencyDivergence k (fourier (forcing m O v).1 k) = 0 :=
  LocalTorusForcing.forcing_spectral_divergence O v k

/-- Local zero-mean universality in the actual Sobolev norm topology, for the
concrete force map whose smooth membership and linearity were proved above. -/
theorem projected_zero_mean_test_mem (m : ℕ) {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O)
    (M : Submodule ℝ (Sobolev (m : ℝ))) (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hXX : ∀ φ, forcing m O (stressXX O φ) ∈ M)
    (hYY : ∀ φ, forcing m O (stressYY O φ) ∈ M)
    (hXY : ∀ φ, forcing m O (stressXY O φ) ∈ M)
    (hW : forcing m O (seedVortexTest R hR hs) ∈ M)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) : forcing m O v ∈ M :=
  LocalUniversality.zero_mean_image_mem hO hconn hR hs (forcing m O)
    M hM hXX hYY hXY hW v hv₀ hv₁

/-- Raw actual smooth local vector fields satisfy the same Sobolev conclusion. -/
theorem smooth_zero_integral_image_mem (m : ℕ) {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O)
    (M : Submodule ℝ (Sobolev (m : ℝ))) (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hXX : ∀ φ, forcing m O (stressXX O φ) ∈ M)
    (hYY : ∀ φ, forcing m O (stressYY O φ) ∈ M)
    (hXY : ∀ φ, forcing m O (stressXY O φ) ∈ M)
    (hW : forcing m O (seedVortexTest R hR hs) ∈ M)
    (f : Plane → Plane) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hfs : tsupport f ⊆ O) (hzero : (∫ p, f p) = 0) :
    forcing m O (vectorTestOfSmoothCompact hf hc hfs) ∈ M :=
  LocalUniversality.smooth_zero_integral_image_mem hO hconn hR hs (forcing m O)
    M hM hXX hYY hXY hW f hf hc hfs hzero

/-- The concrete Sobolev closure of the stress/vortex family is exactly the
closure of the images of all genuine mean-zero local vector tests. -/
theorem generated_projected_space_eq (m : ℕ) {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) :
    LocalUniversality.generatedClosedSubmodule (forcing m O) R hR hs =
      (Submodule.map (forcing m O) (LocalUniversality.zeroMeanSubmodule O)).topologicalClosure :=
  LocalUniversality.generatedClosedSubmodule_eq_zeroMean_image_closure
    hO hconn hR hs (forcing m O)

end FlowAnalysis.SobolevLocalForcing
