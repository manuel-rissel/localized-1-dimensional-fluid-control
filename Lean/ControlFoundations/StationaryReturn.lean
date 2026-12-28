module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.AutonomousLinearizedEuler
public import FlowAnalysis.ReturnClock
public import FlowAnalysis.PhysicalPhaseSpace

/-!
# Affine return for a source in the kernel of the Euler linearization

The homogeneous evolution is the constructed physical Euler evolution.
For a fixed source K satisfying B(Y,K)=0, adding s K gives an actual affine
solution. Composition with the return clock cancels this source at the
endpoint. In the viscous application K is minus viscosity times AY.

The kernel identity is an explicit static hypothesis. This module neither
assumes availability of AY nor proves availability of a transported control.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.StationaryReturn

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalStress
open CoreTransportSobolev MixedLinearity AutonomousLinearizedEuler ReturnClock

abbrev Plane := ℝ × ℝ

def affineField (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0) (s : ℝ) : SmoothField :=
  fromVelocity Y v hY s + s • K

theorem affineField_initial (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    affineField Y v K hY 0 = v := by
  simp only [affineField, fromVelocity_initial Y v hY hv, zero_smul, add_zero]

theorem affineField_divergence (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0)
    (hK : ∀ p, divergence (K : Plane → Plane) p = 0) (s : ℝ) (p : Plane) :
    divergence (affineField Y v K hY s : Plane → Plane) p = 0 := by
  rw [affineField, PhysicalPhaseSpace.divergence_add,
    PhysicalPhaseSpace.divergence_smul, fromVelocity_divergence, hK, mul_zero, add_zero]

/-- The affine equation is derived from the already constructed
homogeneous solution and the static kernel identity. -/
theorem affineField_hasDerivAt (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    (m : ℕ)
    (hkernel : projectedMixed m Y K (smooth _) (smooth _) (periodic _) (periodic _) = 0)
    (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) :
    HasDerivAt (fun r => realize m (affineField Y v K hY r))
      (realize m K - projectedMixed m Y (affineField Y v K hY s)
        (smooth _) (smooth _) (periodic _) (periodic _)) s := by
  have h := (fromVelocity_hasDerivAt Y v hY hv m s hs).add
    ((hasDerivAt_id s).smul_const (realize m K))
  have hf : (fun r => realize m (affineField Y v K hY r)) =
      fun r => realize m (fromVelocity Y v hY r) + r • realize m K := by
    funext r
    simp only [affineField, map_add, map_smul]
  have hm : projectedMixed m Y (affineField Y v K hY s)
      (smooth _) (smooth _) (periodic _) (periodic _) =
      projectedMixed m Y (fromVelocity Y v hY s)
        (smooth _) (smooth _) (periodic _) (periodic _) := by
    change projectedMixed m Y
      (fun p => (fromVelocity Y v hY s : Plane → Plane) p + s • (K : Plane → Plane) p)
      _ _ _ _ = _
    rw [projectedMixed_add_right m Y (fromVelocity Y v hY s) (fun p => s • (K : Plane → Plane) p)
      (smooth _) (smooth _) ((smooth K).const_smul s) (periodic _) (periodic _)
      (fun p n => congrArg (fun w : Plane => s • w) (periodic K p n)),
      projectedMixed_smul_right m Y K (smooth _) (smooth _) (periodic _) (periodic _) s,
      hkernel, smul_zero, add_zero]
  rw [hf, hm]
  convert h using 1
  · funext r
    rfl
  · simp only [one_smul]
    change realize m K - _ = _ + realize m K
    abel

def returnField (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0) (t : ℝ) : SmoothField :=
  affineField Y v K hY (returnClock t)

theorem returnField_endpoints (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    returnField Y v K hY 0 = v ∧ returnField Y v K hY 1 = v := by
  simp only [returnField, returnClock_zero, returnClock_one,
    affineField_initial Y v K hY hv, and_self]

/-- The affine source is multiplied by the signed return velocity.
Its effect cancels exactly at the terminal time. No availability
assumption is imposed on K. -/
theorem returnField_hasDerivAt (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    (m : ℕ)
    (hkernel : projectedMixed m Y K (smooth _) (smooth _) (periodic _) (periodic _) = 0)
    (t : ℝ) :
    HasDerivAt (fun r => realize m (returnField Y v K hY r))
      (returnPulse t • realize m K -
        projectedMixed m (fun p => returnPulse t • (Y : Plane → Plane) p)
          (returnField Y v K hY t) ((smooth Y).const_smul (returnPulse t)) (smooth _)
          (fun p n => congrArg (fun w : Plane => returnPulse t • w) (periodic Y p n))
          (periodic _)) t := by
  have h := (affineField_hasDerivAt Y v K hY hv m hkernel (returnClock t)
    (LinearizedReturn.returnClock_mem_Icc t)).scomp t (returnClock_hasDerivAt t)
  rw [projectedMixed_smul_left m Y _ (smooth _) (smooth _) (periodic _) (periodic _)
    (returnPulse t)]
  simpa only [returnField, Function.comp_def, smul_sub] using h

end ControlFoundations.StationaryReturn
