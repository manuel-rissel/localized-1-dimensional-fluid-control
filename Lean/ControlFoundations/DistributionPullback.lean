module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionMoving
public import ControlFoundations.DistributionVectors
public import ControlFoundations.DistributionAction

/-!
# Pullback of the distributional differential

For a scalar distribution ψ and a constant covector b, the one-form
dψ − b·dx acts on a smooth vector field X by −ψ(div X) − b(mean X).
The pullback under an area-preserving flow acts on tests by the tangent
pushforward. This is an equality on every vector test, including fields
of nonzero mean. All signed flow times are allowed.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionPullback

open Set FlowAnalysis TorusFourier TorusSobolev RealSmoothSobolev PhysicalMean
open PhysicalMeanZeroDensity PhysicalPhaseSpace PhysicalControlMomentum
open LocalizedProjectedSpanning (Source)
open AdjointScalar AdjointMean AdjointStable AdjointTests AdjointPush
open DistributionCancel DistributionAffine DistributionPairing DistributionMoving
open DistributionVectors DistributionEquation DistributionScalarGroup

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 650000

variable {ω : Set Torus} {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

abbrev Covector := (ℝ × ℝ) →ₗ[ℝ] ℝ
abbrev OneForm := SmoothField →ₗ[ℝ] ℝ

def differential (ψ : scalars →ₗ[ℝ] ℝ) (b : Covector) : OneForm :=
  gradient ψ - b.comp average

theorem differential_apply (ψ : scalars →ₗ[ℝ] ℝ) (b : Covector) (X : SmoothField) :
    differential ψ b X = -ψ (curl (rotate X)) - b (physicalMean X) := rfl

def pullback (Z : SmoothField) (t : ℝ) (η : OneForm) : OneForm :=
  η.comp (vectors Z t)

theorem pullback_inverse (Z : SmoothField) (t : ℝ) (η : OneForm) :
    pullback Z (-t) (pullback Z t η) = η := by
  apply LinearMap.ext
  intro X
  change η (vectors Z t (vectors Z (-t) X)) = _
  rw [vectors_neg_right]

theorem rotated (ψ : scalars →ₗ[ℝ] ℝ) (l : Covector) (F : SmoothField) :
    differential ψ (DistributionAffine.slope l) (rotate F) =
    ψ (curl F) - l (physicalMean F) := by
  rw [differential_apply,rotate_rotate,map_neg,map_neg,neg_neg,mean_rotate,slope_apply]
  have hj : ∀ v, GlobalVectorCalculus.quarterTurn
      (GlobalVectorCalculus.quarterTurn v) = -v := fun _ => rfl
  rw [hj,map_neg,neg_neg]

def residual (d : NormalizedLocalizedBump.Data ω)
    (L : Sobolev (m:ℝ) →L[ℝ] ℝ) : OneForm :=
  differential (psi m L) (DistributionAffine.slope (ell d m L))

theorem residual_rotate (d : NormalizedLocalizedBump.Data ω)
    (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (F : SmoothField) :
    residual d L (rotate F) = L (test d m F) := by
  rw [residual,rotated,test_pair]

variable (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (s : Direction ω A) (a : ℝ) (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (hL : Kills A L)
    (d : NormalizedLocalizedBump.Data ω) (ho : IsOpen ω) (hne : ω.Nonempty)

include h hzero hloc hL ho hne in
theorem transported :
    residual d (dual s a L 1) = pullback (Y s) a (residual d L) := by
  apply LinearMap.ext
  intro X
  let F := -rotate X
  have hv : X = rotate F := (rotate_neg_rotate X).symm
  rw [hv,pullback,LinearMap.comp_apply,vectors_rotate,residual_rotate,residual_rotate]
  have he := characteristic h hzero hloc s a L hL d ho hne
    (push (Y s) a F) 1 (right_mem_Icc.mpr zero_le_one)
  rwa [mul_one,push_neg_left] at he

include h hzero hloc hL ho hne in
/-- The pullback identity d(U_Y(a)^*ψ) − ℓ·dx = (Φ_Yᵃ)^*(dψ − ℓ·dx).
The same covector occurs on both sides. -/
theorem one_form :
    differential ((psi m L).comp (U (Y s) (DistributionEquation.div s) a))
      (DistributionAffine.slope (ell d m L)) =
    pullback (Y s) a (differential (psi m L) (DistributionAffine.slope (ell d m L))) := by
  have he := transported h hzero hloc s a L hL d ho hne
  unfold residual at he
  rw [fixed_slope h hzero hloc s a L hL d ho hne 1 (right_mem_Icc.mpr zero_le_one)] at he
  rw [DistributionAction.transpose_signed]
  exact he

end ControlFoundations.DistributionPullback
