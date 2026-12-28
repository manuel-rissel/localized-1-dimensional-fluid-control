module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RotationInterface
public import FlowAnalysis.PhysicalReturnLimit
public import FlowAnalysis.PhysicalEndpointReplacement
public import FlowAnalysis.CanonicalFreeEndpoint

/-!
# The two forces in a stationary return

Write b for the signed return pulse, j for the injection pulse, and Y for
a stationary Euler field. On a time interval of length δ the physical
force is δ⁻² b′(t/δ)Y + δ⁻¹ λ j(t/δ)Z. In particular it has no component
in the direction AY. The term −ν b AY occurs in the equation for the
linearized state. The identity below is an equality in the Sobolev space
of each integer order, with the physical force projected only after
its construction.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TwoPulse

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalStress
open CoreTransportSobolev PhysicalQuadratic ViscousProfiles PhysicalPhaseSpace
open PhysicalForcedReference ReturnClock PhysicalScaling PhysicalControlReachability
open scoped Topology

abbrev Plane := ℝ × ℝ

def correction (ν : ℝ) (Y : SmoothField) : SmoothField :=
  (-ν) • PhysicalAffineReference.laplacian Y

theorem correction_solenoidal (ν : ℝ) (Y : SmoothField)
    (hY : Y ∈ solenoidalFields) : correction ν Y ∈ solenoidalFields :=
  solenoidalFields.smul_mem _ (show PhysicalAffineReference.laplacian Y ∈ solenoidalFields from
    negativeLaplacian_divergence Y (smooth _) (periodic _) hY)

theorem correction_kernel (ν : ℝ) (Y : SmoothField) (m : ℕ)
    (h : projectedMixed m Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0) :
    projectedMixed m Y (correction ν Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0 := by
  exact (projectedMixed_smul_right m Y (PhysicalAffineReference.laplacian Y)
    (smooth _) (smooth _) (periodic _) (periodic _) (-ν)).trans (by rw [h,smul_zero])

theorem scaled_kernel (κ : ℝ) (Y : SmoothField) (m : ℕ)
    (h : projectedMixed m Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0) :
    projectedMixed m (κ • Y : SmoothField) (PhysicalAffineReference.laplacian (κ • Y))
      (smooth _) (smooth _) (periodic _) (periodic _) = 0 := by
  have he : PhysicalAffineReference.laplacian (κ • Y) =
      κ • PhysicalAffineReference.laplacian Y :=
    Subtype.ext (negativeLaplacian_smul (smooth Y) κ)
  rw [he]
  exact (projectedMixed_smul_both m Y (PhysicalAffineReference.laplacian Y)
    (smooth _) (smooth _) (periodic _) (periodic _) κ κ).trans (by rw [h,smul_zero])

theorem scaled_stationary (κ : ℝ) (Y : SmoothField) (m : ℕ)
    (h : selfConvection m Y (smooth _) (periodic _) = 0) :
    selfConvection m (κ • Y : SmoothField) (smooth _) (periodic _) = 0 :=
  (selfConvection_smul m Y (smooth _) (periodic _) κ).trans (by rw [h, smul_zero])

def force (Y Z : SmoothField) (amp δ t : ℝ) : SmoothField :=
  (δ⁻¹)^2 • (deriv returnPulse (t/δ) • Y) +
    δ⁻¹ • ((amp * injectionPulse (t/δ)) • Z)

theorem force_joint_smooth (Y Z : SmoothField) (amp δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane =>
      (force Y Z amp δ q.1 : Plane → Plane) q.2) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => q.1 / δ) :=
    contDiff_fst.div_const δ
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv returnPulse) :=
    (contDiff_infty_iff_deriv.mp returnPulse_contDiff).2
  change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane =>
    (δ⁻¹)^2 • (deriv returnPulse (q.1/δ) • (Y : Plane → Plane) q.2) +
      δ⁻¹ • ((amp * injectionPulse (q.1/δ)) • (Z : Plane → Plane) q.2))
  exact (contDiff_const.fun_smul ((hd.comp ht).fun_smul
    ((smooth Y).comp contDiff_snd))).add (contDiff_const.fun_smul
      ((contDiff_const.mul (injectionPulse_contDiff.comp ht)).fun_smul
        ((smooth Z).comp contDiff_snd)))

def family (Y Z : SmoothField) (amp δ : ℝ) : CanonicalLinearizedProjection.Family where
  value t p := (force Y Z amp δ t : Plane → Plane) p
  smooth := force_joint_smooth Y Z amp δ
  periodic t := periodic (force Y Z amp δ t)

theorem force_tsupport (Y Z : SmoothField) (amp : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (force Y Z amp δ) ⊆ Icc (δ/8) (7*δ/8) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  have htime : t/δ ∉ Icc (1/8 : ℝ) (7/8) := by
    intro h
    apply hn
    constructor
    · linarith [(le_div_iff₀ hδ).mp h.1]
    · linarith [(div_le_iff₀ hδ).mp h.2]
  have hb : injectionPulse (t/δ) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hh := injectionPulse_tsupport_subset h
    exact htime ⟨by linarith [hh.1], by linarith [hh.2]⟩
  apply ht
  simp only [force, hb, AuxiliaryForce.returnPulse_deriv_eq_zero_of_notMem htime,
    zero_smul, mul_zero, smul_zero, add_zero]

theorem projected_force (Y Z : SmoothField) (amp δ t : ℝ) (m : ℕ)
    (hY : Y ∈ solenoidalFields) (hZ : Z ∈ solenoidalFields) :
    projection (m : ℝ) (realize m (field (family Y Z amp δ) t)) =
      (δ⁻¹)^2 • (deriv returnPulse (t/δ) • realize m Y) +
        δ⁻¹ • ((amp * injectionPulse (t/δ)) • realize m Z) := by
  change PhysicalReturnForce.projected m (force Y Z amp δ t) = _
  simp only [force, map_add, map_smul]
  rw [PhysicalReturnForce.projected_apply, PhysicalReturnForce.projected_apply,
    projection_realize m Y hY, projection_realize m Z hZ]

theorem force_available (Y Z : SmoothField) (amp δ t : ℝ) (m : ℕ)
    (hY : Y ∈ solenoidalFields) (hZ : Z ∈ solenoidalFields)
    (S : Reachability (Sobolev (m : ℝ)))
    (hAY : S.Available (realize m Y)) (hAZ : S.Available (realize m Z)) :
    S.Available (projection (m : ℝ) (realize m (field (family Y Z amp δ) t))) := by
  rw [projected_force Y Z amp δ t m hY hZ]
  exact S.available_add (S.available_smul (S.available_smul hAY _) _)
    (S.available_smul (S.available_smul hAZ _) _)

/-- The viscous term in the scaled equation cancels with the affine
source. Stationarity removes the entire quadratic term. -/
theorem scaled_force (Y Z : SmoothField) (amp ν : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (t : ℝ) (m : ℕ) (hY : Y ∈ solenoidalFields) (hZ : Z ∈ solenoidalFields)
    (hstat : selfConvection m Y (smooth _) (periodic _) = 0) :
    projection (m : ℝ) (realize m (field (family Y Z amp δ) (δ*t))) =
      scaledAuxiliaryForce m (returnPulse t • Y : SmoothField) (smooth _) (periodic _)
        (deriv returnPulse t • realize m Y)
        (returnPulse t • realize m (correction ν Y) +
          (amp * injectionPulse t) • realize m Z) δ ν := by
  have hv : viscousSobolev m (returnPulse t • Y : SmoothField) (smooth _) (periodic _) =
      returnPulse t • realize m (PhysicalAffineReference.laplacian Y) :=
    viscousSobolev_smul m Y (smooth _) (periodic _) _
  rw [projected_force Y Z amp δ (δ*t) m hY hZ, mul_div_cancel_left₀ t hδ.ne',
    scaledAuxiliaryForce, scaled_stationary _ Y m hstat, add_zero, hv, correction,
    map_smul, neg_smul, smul_neg, smul_comm ν (returnPulse t), ← add_assoc,
    add_neg_cancel, zero_add]

end ControlFoundations.TwoPulse
