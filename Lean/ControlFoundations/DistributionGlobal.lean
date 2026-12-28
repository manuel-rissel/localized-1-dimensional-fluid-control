module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionPullback
public import ControlFoundations.AdjointCover
public import ControlFoundations.DistributionDirections

/-!
# From local affine distributions to the global one-form identity

Move a test into the control region by a word of flows. At each step the
scalar distribution changes by the transposed linearized Euler group.
The same covector is subtracted at each step. A partition of unity then
gives the result for arbitrary smooth vector tests.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionGlobal

open Set FlowAnalysis TorusFourier TorusSobolev RealSmoothSobolev PhysicalMean
open PhysicalMeanZeroDensity PhysicalPhaseSpace PhysicalControlMomentum
open LocalizedProjectedSpanning (Source)
open AdjointScalar AdjointMean AdjointStable AdjointTests AdjointPush
open DistributionCancel DistributionAffine DistributionPairing DistributionMoving
open DistributionVectors DistributionEquation DistributionScalarGroup DistributionPullback

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 650000

variable {ω : Set Torus} {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

def Vanish (A : Submodule ℝ (Sobolev (m:ℝ))) (d : NormalizedLocalizedBump.Data ω)
    (X : SmoothField) : Prop :=
  ∀ L : Sobolev (m:ℝ) →L[ℝ] ℝ, Kills A L → residual d L X = 0

theorem backward (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (ho : IsOpen ω) (hne : ω.Nonempty) (d : NormalizedLocalizedBump.Data ω)
    (s : Direction ω A) (t : ℝ) (X : SmoothField)
    (hg : Vanish A d (vectors (Y s) t X)) : Vanish A d X := by
  intro L hL
  have he := one_form h hzero hloc s (-t) L hL d ho hne
  rw [DistributionAction.transpose_signed] at he
  have eq : residual d (dual s (-t) L 1) = pullback (Y s) (-t) (residual d L) := by
    unfold DistributionPullback.residual
    rw [fixed_slope h hzero hloc s (-t) L hL d ho hne _ (right_mem_Icc.mpr zero_le_one)]
    exact he
  have hz := hg _ (annihilates h hzero s (-t) L hL 1 (right_mem_Icc.mpr zero_le_one))
  rw [eq,pullback,LinearMap.comp_apply,vectors_neg_left] at hz
  exact hz

theorem everywhere (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (ho : IsOpen ω) (hne : ω.Nonempty) (d : NormalizedLocalizedBump.Data ω) :
    ∀ X, Vanish A d X := by
  obtain ⟨V,hV,hn,hs,hfam⟩ := DistributionDirections.family hA hloc ho hne
  apply AdjointCover.globalization hV hn (Vanish A d)
  · intro X Z hX hZ L hL
    rw [map_add,hX L hL,hZ L hL,add_zero]
  · intro X hX L hL
    change gradient (psi m L) X - DistributionAffine.slope (ell d m L) (physicalMean X) = 0
    exact sub_eq_zero.mpr (gradient_local (local_curl hloc d hL) X (hX.trans hs))
  · intro s t X
    obtain ⟨Z,hZ⟩ := hfam s
    refine ⟨vectors (Y Z) t X,?_, backward h hzero hloc ho hne d Z t X⟩
    rw [vectors_tsupport,hZ,source_velocity]
    exact Subset.rfl

end ControlFoundations.DistributionGlobal
