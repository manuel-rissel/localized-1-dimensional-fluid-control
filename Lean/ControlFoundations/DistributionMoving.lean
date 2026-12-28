module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionEquation
public import ControlFoundations.AdjointSpatialLie

/-!
# Differentiation along characteristics

The offset in the distributional gradient is fixed by the three
local moment tests. The derivative of the moving test cancels the
transport term in the transposed equation.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionMoving
open Set FlowAnalysis TorusFourier TorusSobolev RealSmoothSobolev PhysicalMean
open PhysicalMeanZeroDensity PhysicalPhaseSpace PhysicalControlMomentum
open LocalizedProjectedSpanning (Source)
open AdjointScalar AdjointMean AdjointStable AdjointTests AdjointPush
open DistributionCancel DistributionAffine DistributionTranspose DistributionPairing
open DistributionSkew (product)
open DistributionEquation
open GlobalVectorCalculus (quarterTurn)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 650000

variable {ω : Set Torus} {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

theorem mean_lie (Z F : SmoothField) :
    physicalMean (lie Z F) = quarterTurn (physicalMean (product (curl F) Z)) := by
  rw [← mean_rotate]
  apply physicalMean_eq_of_momentum_eq 0
  rw [← momentum_projection,AdjointSpatial.project_lie,momentum_projection]
  have he : AdjointSpatial.spin F Z = rotate (product (curl F) Z) := by
    apply Subtype.ext
    funext x
    rw [rotate_apply,DistributionSkew.product_apply]
    exact (map_smul LinearizedProjectionBounds.quarterTurnCLM _ _).symm
  rw [he]

theorem lie_slope (l : (ℝ × ℝ) →ₗ[ℝ] ℝ) (Z F : SmoothField) (a : ℝ) :
    DistributionAffine.slope l (physicalMean (product (curl F) (a • Z))) =
      -(a * l (physicalMean (lie Z F))) := by
  have he : product (curl F) (a • Z) = a • product (curl F) Z :=
    Subtype.ext (funext fun p => smul_comm ((curl F : (ℝ × ℝ) → ℝ) p) a
      ((Z : (ℝ × ℝ) → (ℝ × ℝ)) p))
  rw [he,mean_lie]
  change DistributionAffine.slope l (average (a • product (curl F) Z)) = _
  rw [map_smul,map_smul,smul_eq_mul,slope_apply,mul_neg]
  rfl

/-- The centered action is the scalar functional on the curl minus
the fixed derivative coefficient paired with the spatial mean. -/
def test (d : NormalizedLocalizedBump.Data ω) (m : ℕ) (F : SmoothField) :
    Sobolev (m:ℝ) := centeredProjection d m (realize m F)

theorem test_eq (d : NormalizedLocalizedBump.Data ω) (m : ℕ) (F : SmoothField) :
    test d m F = realize m (lerayField (center d F)) :=
  centeredProjection_realize d m F

theorem test_pair (d : NormalizedLocalizedBump.Data ω)
    (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (F : SmoothField) :
    L (test d m F) = psi m L (curl F) - ell d m L (physicalMean F) := by
  rw [test_eq,pairing]

variable (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (s : Direction ω A) (a : ℝ) (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (hL : Kills A L)
    (d : NormalizedLocalizedBump.Data ω) (ho : IsOpen ω) (hne : ω.Nonempty)

include h hzero hloc hL ho hne in
theorem weak_derivative (F : SmoothField) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun u => dual s a L u (test d m F))
      (-(a * dual s a L r (test d m (lie (Y s) F)))) (Icc 0 1) r := by
  have hd := (cancellation h hzero hloc s a L hL d (curl F) r hr).sub_const
    (ell d m L (physicalMean F))
  rw [transport_smul,transport_lie _ _ (DistributionEquation.div s),map_smul,smul_eq_mul,
    lie_slope] at hd
  have H (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      dual s a L u (test d m F) =
        evolve s a L u (curl F) - ell d m L (physicalMean F) := by
    rw [test_pair,fixed_slope h hzero hloc s a L hL d ho hne _ hu]
    rfl
  have hx := hd.congr (f₁ := fun u => dual s a L u (test d m F)) H (H r hr)
  rw [test_pair d _ (lie _ _),mul_sub,neg_sub]
  convert hx using 1
  change _ - _ = - (a * psi m (dual s a L r) _) - - _
  ring

theorem test_derivative (m : ℕ) (Z F : SmoothField) (r : ℝ) :
    HasDerivAt (fun u => test d m (push Z (-(a*u)) F))
      (a • test d m (lie Z (push Z (-(a*r)) F))) r := by
  have hi : HasDerivAt (fun u : ℝ => -(a*u)) (-a) r := by
    have ht := ((hasDerivAt_id' r).const_mul a).neg
    rw [mul_one] at ht
    exact ht
  have hx := (push_hasDerivAt m Z F (-(a*r))).scomp r hi
  have ht := (centeredProjection d m).hasFDerivAt.comp_hasDerivAt r hx
  simpa only [test,Function.comp_def,neg_smul,smul_neg,neg_neg,map_smul] using ht

include h hzero hloc hL ho hne in
theorem characteristic_derivative (F : SmoothField) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun u => dual s a L u (test d m (push (Y s) (-(a*u)) F)))
      0 (Icc 0 1) r := by
  obtain ⟨C,hC⟩ := adjoint_bound m _ (scaled s a) L
  let G := push (Y s) (-(a*r)) F
  have hd := weak_derivative h hzero hloc s a L hL d ho hne G r hr
  have hc := (weak_derivative h hzero hloc s a L hL d ho hne
    (lie (Y s) G) r hr).continuousWithinAt
  have hc' : ContinuousWithinAt (fun u => dual s a L u (a • test d m (lie (Y s) G)))
      (Icc 0 1) r := by
    simp only [map_smul,smul_eq_mul]
    exact continuousWithinAt_const.mul hc
  have hh := moving (L := dual s a L) hC
    (test_derivative a d m (Y s) F r).hasDerivWithinAt hd hc'
  rw [map_smul,smul_eq_mul] at hh
  simpa only [G,neg_add_cancel] using hh

include h hzero hloc hL ho hne in
theorem characteristic (F : SmoothField) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    dual s a L r (test d m (push (Y s) (-(a*r)) F)) = L (test d m F) := by
  have hd := characteristic_derivative h hzero hloc s a L hL d ho hne F
  have he := constant_of_derivWithin_zero (fun u hu => (hd u hu).differentiableWithinAt)
    (fun u hu => (hd u ⟨hu.1,hu.2.le⟩).derivWithin
      (uniqueDiffOn_Icc zero_lt_one u ⟨hu.1,hu.2.le⟩)) r hr
  rw [mul_zero,neg_zero,push_zero,test_eq d m F,dual,adjoint_apply _ _ _ _ _
    (left_mem_Icc.mpr zero_le_one) _ (lerayField_divergence _),
    AdjointEvolution.S_initial _ _ _ (lerayField_divergence _)] at he
  rw [test_eq d m F]
  exact he

end ControlFoundations.DistributionMoving
