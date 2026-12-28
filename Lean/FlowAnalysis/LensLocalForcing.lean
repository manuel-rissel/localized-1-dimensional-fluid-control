module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevLens
public import FlowAnalysis.SobolevLocalForcing

@[expose] public section

/-!
# The projected lens limit is the actual localized stress force

This identifies the Sobolev limit with the concrete local force map applied
to the genuine symmetric-stress derivative test. Periodization and actual
differentiation are interchanged by the proved locally finite sum theorem.
Closed-subspace membership then passes to this identified limit.
-/

noncomputable section

namespace FlowAnalysis.LensLocalForcing

open Set Filter KillingRigidity DistributionAffine2D DistributionVortex
open PhysicalStress TorusSmooth SobolevLens TorusFourier
open scoped Topology

abbrev Plane := ℝ × ℝ

theorem periodizedTest_derivative (O : Set Plane) (φ : localTests O) (d p : Plane) :
    LocalTorusForcing.periodizedTest O (testDerivative O d φ) (LocalTorusForcing.toTorus p) =
      fderiv ℝ (Periodization.periodize 1 (φ : SchwartzMap Plane ℝ)) p d := by
  have h := congrFun (Periodization.directionalWord_periodize zero_lt_one φ.property.1
    ((φ : SchwartzMap Plane ℝ).smooth ⊤) [d]) p
  exact h.symm

theorem continuousVector_symmetricStress (O : Set Plane) (a b c : ℝ)
    (φ : localTests O) (p : Plane) :
    LocalTorusForcing.continuousVector O (symmetricStressDivergence O a b c φ)
      (LocalTorusForcing.toTorus p) = WithLp.toLp 2
      ![((a * fderiv ℝ (Periodization.periodize 1 (φ : SchwartzMap Plane ℝ)) p (1, 0) +
          b * fderiv ℝ (Periodization.periodize 1 (φ : SchwartzMap Plane ℝ)) p (0, 1) : ℝ) : ℂ),
        ((b * fderiv ℝ (Periodization.periodize 1 (φ : SchwartzMap Plane ℝ)) p (1, 0) +
          c * fderiv ℝ (Periodization.periodize 1 (φ : SchwartzMap Plane ℝ)) p (0, 1) : ℝ) : ℂ)] := by
  ext i
  fin_cases i
  · change ((LocalTorusForcing.periodizedTest O
      (a • testDerivative O (1, 0) φ + b • testDerivative O (0, 1) φ)
      (LocalTorusForcing.toTorus p) : ℝ) : ℂ) = _
    rw [LocalTorusForcing.periodizedTest_add, LocalTorusForcing.periodizedTest_smul,
      LocalTorusForcing.periodizedTest_smul]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, periodizedTest_derivative]
    rfl
  · change ((LocalTorusForcing.periodizedTest O
      (b • testDerivative O (1, 0) φ + c • testDerivative O (0, 1) φ)
      (LocalTorusForcing.toTorus p) : ℝ) : ℂ) = _
    rw [LocalTorusForcing.periodizedTest_add, LocalTorusForcing.periodizedTest_smul,
      LocalTorusForcing.periodizedTest_smul]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, periodizedTest_derivative]
    rfl

theorem directional_mul_constant {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (c : ℝ) (d : Plane) :
    directional (fun x => f x * c) d p = c * directional f d p := by
  rw [directional_mul hf (differentiableAt_const c)]
  simp [directional]

theorem periodicLensDivergenceLimit_formula (a : Circle) (O : Set Plane)
    (φ : localTests O) (p : Plane) :
    periodicLensDivergenceLimit a 1 (φ : SchwartzMap Plane ℝ) p =
      (LensRotation.limitMass a .nn *
          fderiv ℝ (Periodization.periodize 1 (φ : SchwartzMap Plane ℝ)) p (1, 0) +
        LensRotation.limitMass a .ne *
          fderiv ℝ (Periodization.periodize 1 (φ : SchwartzMap Plane ℝ)) p (0, 1),
       LensRotation.limitMass a .ne *
          fderiv ℝ (Periodization.periodize 1 (φ : SchwartzMap Plane ℝ)) p (1, 0) +
        LensRotation.limitMass a .ee *
          fderiv ℝ (Periodization.periodize 1 (φ : SchwartzMap Plane ℝ)) p (0, 1)) := by
  have hf := (Periodization.contDiff_periodize zero_lt_one φ.property.1
    ((φ : SchwartzMap Plane ℝ).smooth ⊤)).differentiable (by simp) p
  change (directional (fun x => Periodization.periodize 1 (φ : SchwartzMap Plane ℝ) x *
      LensRotation.limitMass a .nn) (1, 0) p +
    directional (fun x => Periodization.periodize 1 (φ : SchwartzMap Plane ℝ) x *
      LensRotation.limitMass a .ne) (0, 1) p,
    directional (fun x => Periodization.periodize 1 (φ : SchwartzMap Plane ℝ) x *
      LensRotation.limitMass a .ne) (1, 0) p +
    directional (fun x => Periodization.periodize 1 (φ : SchwartzMap Plane ℝ) x *
      LensRotation.limitMass a .ee) (0, 1) p) = _
  rw [directional_mul_constant hf, directional_mul_constant hf,
    directional_mul_constant hf, directional_mul_constant hf]
  rfl

/-- The actual continuous field underlying the lens limit is precisely the
periodized symmetric-stress test field, before Leray projection. -/
theorem limitSmooth_continuousVector (a : Circle) (O : Set Plane) (φ : localTests O) :
    vectorContinuous (limitSmooth a φ.property.1 ((φ : SchwartzMap Plane ℝ).smooth ⊤)) =
      LocalTorusForcing.continuousVector O (symmetricStressDivergence O
        (LensRotation.limitMass a .nn) (LensRotation.limitMass a .ne)
        (LensRotation.limitMass a .ee) φ) := by
  ext q i
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  rw [continuousVector_symmetricStress]
  fin_cases i
  · change ((periodicLensDivergenceLimit a 1 (φ : SchwartzMap Plane ℝ) p).1 : ℂ) = _
    rw [periodicLensDivergenceLimit_formula]
    rfl
  · change ((periodicLensDivergenceLimit a 1 (φ : SchwartzMap Plane ℝ) p).2 : ℂ) = _
    rw [periodicLensDivergenceLimit_formula]
    rfl

/-- Identification inside the genuine Sobolev space, not only pointwise or
at the level of a formal Fourier symbol. -/
theorem projectedLimit_eq_forcing (m : ℕ) (a : Circle) (O : Set Plane)
    (φ : localTests O) :
    projectedLimit m a φ.property.1 ((φ : SchwartzMap Plane ℝ).smooth ⊤) =
      SobolevLocalForcing.forcing m O (symmetricStressDivergence O
        (LensRotation.limitMass a .nn) (LensRotation.limitMass a .ne)
        (LensRotation.limitMass a .ee) φ) := by
  apply Subtype.ext
  change TorusFourier.leray (TorusFourier.ofContinuous (vectorContinuous
    (limitSmooth a φ.property.1 ((φ : SchwartzMap Plane ℝ).smooth ⊤)))) = _
  rw [limitSmooth_continuousVector]
  rfl

/-- A closed real subspace containing an actual projected lens-convolution
sequence contains the identified local stress force. Nontriviality of the
parameter filter is required for passing membership to its limit. -/
theorem limitStress_mem (m : ℕ) (a : Circle) (O : Set Plane) {R : ℝ}
    (hR : 0 < R) {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4) (hηlim : Tendsto η l (𝓝 0))
    (M : Submodule ℝ (TorusSobolev.Sobolev (m : ℝ)))
    (hM : IsClosed (M : Set (TorusSobolev.Sobolev (m : ℝ)))) (φ : localTests O)
    (hmem : ∀ i, projectedLens m a hR (η i) φ.property.1
      ((φ : SchwartzMap Plane ℝ).smooth ⊤) ∈ M) :
    SobolevLocalForcing.forcing m O (symmetricStressDivergence O
      (LensRotation.limitMass a .nn) (LensRotation.limitMass a .ne)
      (LensRotation.limitMass a .ee) φ) ∈ M := by
  rw [← projectedLimit_eq_forcing]
  exact hM.mem_of_tendsto
    (tendsto_projectedLens m a hR hadmissible hηlim φ.property.1
      ((φ : SchwartzMap Plane ℝ).smooth ⊤)) (Eventually.of_forall hmem)

end FlowAnalysis.LensLocalForcing
