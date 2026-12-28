module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.AdjointScalar
public import FlowAnalysis.LensLocalForcing
public import FlowAnalysis.DistributionConnected

/-!
# Local tests for periodic scalar distributions

Periodization converts compact smooth planar tests into smooth scalar
torus tests. The slope of a scalar affine distribution is the linear
functional obtained from its curl pairing by the negative quarter-turn.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionAffine

open Set MeasureTheory FlowAnalysis TorusFourier RealSmoothSobolev PhysicalMean
open LocalTorusForcing Periodization GlobalVectorCalculus AdjointScalar
open KillingRigidity (localTests TestFunctional distributionDerivative testDerivative)
open DistributionAffine2D (integralFunctional)

abbrev Plane := ℝ × ℝ

/-- The values on local curls depend only on the two component means. -/
def Local (ω : Set Torus) (ψ : scalars →ₗ[ℝ] ℝ) (l : Plane →ₗ[ℝ] ℝ) : Prop :=
  ∀ F : SmoothField, tsupport (quotient F (smooth _) (periodic _)) ⊆ ω →
    ψ (curl F) = l (physicalMean F)

def rotation : Plane →ₗ[ℝ] Plane where
  toFun := quarterTurn
  map_add' v w := by simp [quarterTurn, add_comm]
  map_smul' a v := by simp [quarterTurn]

def slope (l : Plane →ₗ[ℝ] ℝ) : Plane →ₗ[ℝ] ℝ := -(l.comp rotation)

theorem slope_apply (l : Plane →ₗ[ℝ] ℝ) (v : Plane) : slope l v = -l (quarterTurn v) := rfl

def scalarSupport (f : scalars) : Set Torus :=
  tsupport (quotient (encode f) (smooth _) (periodic _))

def per (O : Set Plane) : localTests O →ₗ[ℝ] scalars where
  toFun φ := ⟨periodize 1 (φ : SchwartzMap Plane ℝ),
    contDiff_periodize zero_lt_one φ.property.1 ((φ : SchwartzMap Plane ℝ).smooth ⊤),
    periodize_shift _ _⟩
  map_add' φ χ := Subtype.ext (periodize_add zero_lt_one φ.property.1 χ.property.1)
  map_smul' a φ := Subtype.ext (periodize_smul_const 1 (φ : SchwartzMap Plane ℝ) a)

theorem per_apply (O : Set Plane) (φ : localTests O) (p : Plane) :
    (per O φ : Plane → ℝ) p = periodizedTest O φ (toTorus p) := rfl

theorem per_support (O : Set Plane) (φ : localTests O) : scalarSupport (per O φ) ⊆ toTorus '' O := by
  refine Subset.trans ?_ (periodizedTest_tsupport_subset_control O φ)
  apply closure_mono
  intro q h
  obtain ⟨p,rfl⟩ := toTorus_surjective q
  intro hz
  apply h
  change ((periodizedTest O φ (toTorus p)), (0:ℝ)) = 0
  exact Prod.ext hz rfl

theorem per_mean (O : Set Plane) (φ : localTests O) :
    AdjointScalar.mean (per O φ) = integralFunctional O φ := by
  change (∫ p in Icc ((0:ℝ), (0:ℝ)) (1,1), periodize 1 (φ : SchwartzMap Plane ℝ) p) = ∫ p, (φ : SchwartzMap Plane ℝ) p
  simpa only [zero_add] using
    PeriodizationUnfolding.integral_periodize_closedCell
      (φ : SchwartzMap Plane ℝ).continuous φ.property.1 0 0

end ControlFoundations.DistributionAffine
