module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodRoughControlFamilies

@[expose] public section

/-!
# Standard evolution interfaces for the L2 control theorem

`StandardEvolution` records existence, regularization and continuity
properties on the real solenoidal phase space. For positive viscosity,
`ConstructedStandardEvolution.standardEvolution` constructs its inhabitants.  In particular, it
has no controllability, availability, approximation, energy inequality,
weak-equation or uniqueness field.  Energy properties and weak equations
of the constructed controlled witnesses are proved separately.

This module also identifies the endpoint error with the actual ordinary
spatial-volume L2 norm, for arbitrary actual L2 equivalence classes.
-/

noncomputable section

namespace FlowAnalysis.MainTheoremInterfaces

open Set MeasureTheory PhysicalEndpointExtension PeriodRealSobolev
open RealOrderPhysicalTrajectories
open scoped NNReal

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

/-- The evolution and endpoint properties used by the L2 control theorem.
`ConstructedStandardEvolution.standardEvolution` supplies these properties
for every positive viscosity. -/
structure StandardEvolution (ν : ℝ) where
  constantForce : DirectPhysicalAvailability.ConstantForceData ν
  smoothForce : SmoothForcedEvolution.Data ν
  endpoint : ℝ≥0 → Phase ((controlOrder 0 : ℕ) : ℝ) →
    Phase ((controlOrder 0 : ℕ) : ℝ)
  compatible : Compatible constantForce.toFreeData (controlOrder 0) endpoint
  endpoint_continuous : ∀ t, Continuous (endpoint t)
  endpoint_joint_zero : ∀ (v : RealSmoothSobolev.SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0),
    ContinuousAt
      (fun p : ℝ≥0 × Phase ((controlOrder 0 : ℕ) : ℝ) => endpoint p.1 p.2)
      (0, ofSmooth (controlOrder 0) v hv)
  regularizingFree : ∀ u : Phase ((0 : ℕ) : ℝ),
    RoughPhysicalTrajectories.RegularizingFreeCurve ν u.val

theorem main_control_order : controlOrder 0 = 4 := by
  norm_num [controlOrder]

/-- The ordinary-volume L2 norm in dimension two.  The underlying actual
Lp classes use probability Haar measure, so the norm acquires the factor L. -/
def ordinaryL2Norm {L : ℝ} (hL : 0 < L) (u : PeriodL2.Space hL) : ℝ := L * ‖u‖

theorem ordinaryL2Norm_nonneg {L : ℝ} (hL : 0 < L) (u : PeriodL2.Space hL) :
    0 ≤ ordinaryL2Norm hL u := mul_nonneg hL.le (norm_nonneg _)

theorem volumeNorm_zero {L : ℝ} (hL : 0 < L) (u : PeriodRealSobolev.Space hL 0) :
    volumeNorm hL 0 le_rfl u = ordinaryL2Norm hL u.val := by
  rw [volumeNorm, physicalNorm_zero]
  rfl

/-- The norm is literally the square root of the sum of actual component
integrals against ordinary volume on the quotient torus. -/
theorem ordinaryL2Norm_eq_integral {L : ℝ} (hL : 0 < L) (u : PeriodL2.Space hL) :
    ordinaryL2Norm hL u = Real.sqrt
      (∑ i : Fin 2, ∫ q, ‖u i q‖ ^ 2 ∂PeriodVolumeNormalization.volume hL) := by
  have h := volumeNorm_zero_sq_integral hL (ofL2 hL u)
  rw [volumeNorm_zero, ofL2_underlying] at h
  rw [← h, Real.sqrt_sq (ordinaryL2Norm_nonneg hL u)]

/-- The initial state uses the natural-order-zero convention of the
natural-order trajectory interface. Its underlying L2 equivalence class is exact. -/
def initialL2 {L : ℝ} (hL : 0 < L) (u : PeriodL2.Space hL) :
    PeriodRealSobolev.Space hL ((0 : ℕ) : ℝ) :=
  ⟨u, by simpa only [Nat.cast_zero, ofL2_underlying] using (ofL2 hL u).property⟩

@[simp] theorem initialL2_underlying {L : ℝ} (hL : 0 < L) (u : PeriodL2.Space hL) :
    (initialL2 hL u).val = u := rfl

/-- An actual physical L2 state is normalized into the standard real,
weakly solenoidal phase space.  Both constraints are proved under pullback. -/
def normalizedInitial {L : ℝ} (hL : 0 < L) (u : PeriodL2.Space hL)
    (hu : PeriodL2.IsReal hL u)
    (hdiv : PeriodWeakDivergence.IsWeaklySolenoidal hL u) : Phase ((0 : ℕ) : ℝ) :=
  ⟨normalize hL ((0 : ℕ) : ℝ) (initialL2 hL u),
    PeriodRoughControlFamilies.normalize_isReal hL _ (initialL2 hL u)
      (by simpa only [initialL2_underlying] using hu),
    PeriodRoughControlFamilies.normalize_isWeaklySolenoidal hL _ (initialL2 hL u)
      (by simpa only [initialL2_underlying] using hdiv)⟩

@[simp] theorem normalizedInitial_coe {L : ℝ} (hL : 0 < L)
    (u : PeriodL2.Space hL) (hu : PeriodL2.IsReal hL u)
    (hdiv : PeriodWeakDivergence.IsWeaklySolenoidal hL u) :
    (normalizedInitial hL u hu hdiv).val =
      normalize hL ((0 : ℕ) : ℝ) (initialL2 hL u) := rfl

/-- At target order zero, the terminal field is exactly the continuous
actual L2 state evaluated at the prescribed terminal time. -/
theorem terminal_state_zero {L : ℝ} {hL : 0 < L} {ν T : ℝ}
    {E : Submodule ℝ (PeriodGeometry.Field L)}
    {x : PeriodRealSobolev.Space hL ((0 : ℕ) : ℝ)}
    {y : PeriodRealSobolev.Space hL 0}
    (w : PeriodRoughTrajectories.Trajectory hL 0 ν E T x y) :
    (w.state T).val = y.val := by
  have hstate := congrArg Subtype.val (w.state_matches T w.duration_pos)
  have hterminal := congrArg Subtype.val w.terminal
  rw [realize_underlying] at hstate hterminal
  exact hstate.symm.trans hterminal

end FlowAnalysis.MainTheoremInterfaces
