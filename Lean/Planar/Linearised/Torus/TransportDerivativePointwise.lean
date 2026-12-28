module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.TransportDerivativeField
public import Planar.Linearised.Torus.Reconstruction

/-! # Spatial advection in physical coordinates

The first component of the extended operator is the physical spatial
derivative in direction Y. The reciprocal factor in the reference field
cancels the spatial scaling in the lifted representative.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth smooth)
open FlowSobolevGenerator (smoothGenerator generator_ofSmooth)
open scoped ContDiff
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
local notation "I" => Time S
set_option maxHeartbeats 600000

theorem advection_lift (t : I) (v : SmoothField) (x : Plane) :
    scalarLift (readScalar (A.advection 2 t (ofSmooth 3 v))) x =
      fderiv ℝ (scalarLift (readScalar (ofSmooth 2 v))) x (lift (Y t) x) := by
  have h := (((smooth v).differentiable (by simp) _).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul period⁻¹)).fst
  rw [advection, generator_ofSmooth, readScalar_lift, readScalar_lift]
  change (fderiv ℝ v.val (period⁻¹ • x)
    (period⁻¹ • lift (Y t) (period • period⁻¹ • x))).1 = _
  rw [smul_inv_smul₀ period_pos.ne']
  exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (lift (Y t) x)) h.fderiv).symm

theorem advection_ae (m : ℕ) (t : I) (v : SmoothField) :
    ∀ᵐ q ∂haar, scalar m (A.advection m t (ofSmooth (m+1) v)) q =
      fderiv ℝ (scalarLift (readScalar (ofSmooth 2 v))) (representative q) (Y t q) := by
  rw [advection,generator_ofSmooth]
  let w := smoothGenerator (A.reference t) v
  filter_upwards [scalar_ae m (ofSmooth m w), physical_ofSmooth_ae m w 0] with q hq hw
  have hr : toTorus (representative q) = q := by
    funext i
    fin_cases i <;> exact Quotient.out_eq _
  have h := A.advection_lift t v (representative q)
  rw [advection, generator_ofSmooth, readScalar_lift, lift, hr] at h
  rw [hq,hw]
  exact h

end Planar.Linearised.Periodic.Operators
