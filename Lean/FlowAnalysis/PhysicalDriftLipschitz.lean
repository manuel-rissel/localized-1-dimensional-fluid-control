module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothFreeEvolution
public import FlowAnalysis.PhysicalControlReachability
public import FlowAnalysis.PhysicalPulseBounds

@[expose] public section

/-!
# Actual Navier--Stokes drift estimates with the correct loss of orders

The drift is formed from genuine physical differentiation and projection.
It is locally Lipschitz from the actual smooth H^(m+2) domain to H^m.
No bounded same-order transport or Stokes operator is asserted.
-/

noncomputable section

namespace FlowAnalysis.PhysicalDriftLipschitz

open RealSmoothSobolev TorusSobolev PhysicalQuadratic ViscousProfiles
open SobolevProductEstimates SobolevScale PhysicalPulseBounds

/-- The actual ordered projected convection is bilinear on smooth fields. -/
def convection (m : ℕ) : SmoothField →ₗ[ℝ] SmoothField →ₗ[ℝ] Sobolev (m : ℝ) where
  toFun u := {
    toFun v := projectedTransport m u v (smooth u) (smooth v) (periodic u) (periodic v)
    map_add' v w := projectedTransport_add_right m u v w
      (smooth u) (smooth v) (smooth w) (periodic u) (periodic v) (periodic w)
    map_smul' c v := projectedTransport_smul_right m u v
      (smooth u) (smooth v) (periodic u) (periodic v) c }
  map_add' u v := by
    ext w
    exact projectedTransport_add_left m u v w
      (smooth u) (smooth v) (smooth w) (periodic u) (periodic v) (periodic w)
  map_smul' c u := by
    ext v
    exact projectedTransport_smul_left m u v
      (smooth u) (smooth v) (periodic u) (periodic v) c

/-- The actual negative Laplacian is linear on its smooth physical domain. -/
def stokes (m : ℕ) : SmoothField →ₗ[ℝ] Sobolev (m : ℝ) where
  toFun u := viscousSobolev m u (smooth u) (periodic u)
  map_add' u v := viscousSobolev_add m u v (smooth u) (smooth v) (periodic u) (periodic v)
  map_smul' c u := viscousSobolev_smul m u (smooth u) (periodic u) c

theorem convection_norm_le (m : ℕ) (u v : SmoothField) :
    ‖convection m u v‖ ≤
      transportConstant m * ‖realize (m + 2) u‖ * ‖realize (m + 2) v‖ :=
  norm_projectedTransport_le m u v (smooth u) (smooth v) (periodic u) (periodic v)

theorem stokes_norm_le (m : ℕ) (u : SmoothField) :
    ‖stokes m u‖ ≤ viscousConstant * ‖realize (m + 2) u‖ :=
  norm_viscousSobolev_le m u (smooth u) (periodic u)

theorem convection_diagonal_sub (m : ℕ) (u v : SmoothField) :
    convection m u u - convection m v v =
      convection m (u - v) u + convection m v (u - v) := by
  simp only [map_sub, LinearMap.sub_apply]
  abel

theorem convection_diagonal_sub_norm_le (m : ℕ) (u v : SmoothField) :
    ‖convection m u u - convection m v v‖ ≤
      transportConstant m * (‖realize (m + 2) u‖ + ‖realize (m + 2) v‖) *
        ‖realize (m + 2) (u - v)‖ := by
  rw [convection_diagonal_sub]
  calc
    _ ≤ ‖convection m (u - v) u‖ + ‖convection m v (u - v)‖ := norm_add_le _ _
    _ ≤ transportConstant m * ‖realize (m + 2) (u - v)‖ * ‖realize (m + 2) u‖ +
        transportConstant m * ‖realize (m + 2) v‖ * ‖realize (m + 2) (u - v)‖ :=
      add_le_add (convection_norm_le m _ _) (convection_norm_le m _ _)
    _ = _ := by ring

def lipschitzConstant (m : ℕ) (ν M : ℝ) : ℝ :=
  ν * viscousConstant + 2 * transportConstant m * M

theorem lipschitzConstant_nonneg (m : ℕ) {ν M : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M) :
    0 ≤ lipschitzConstant m ν M := by
  have hA := viscousConstant_nonneg
  have hB := transportConstant_nonneg m
  unfold lipschitzConstant
  positivity

theorem rhs_eq (m : ℕ) (ν : ℝ) (u : SmoothField) :
    SmoothFreeEvolution.rhs m ν u = -(ν • stokes m u) - convection m u u := by
  simp only [SmoothFreeEvolution.rhs, neg_smul]
  rfl

/-- A bounded H^(m+2) physical set has a genuine H^(m+2)-to-H^m drift
Lipschitz bound, with every spatial operator estimate discharged. -/
theorem rhs_sub_norm_le (m : ℕ) {ν M : ℝ} (hν : 0 ≤ ν)
    (u v : SmoothField) (hu : ‖realize (m + 2) u‖ ≤ M)
    (hv : ‖realize (m + 2) v‖ ≤ M) :
    ‖SmoothFreeEvolution.rhs m ν u - SmoothFreeEvolution.rhs m ν v‖ ≤
      lipschitzConstant m ν M * ‖realize (m + 2) (u - v)‖ := by
  have hC := transportConstant_nonneg m
  have hB : ‖convection m u u - convection m v v‖ ≤
      (2 * transportConstant m * M) * ‖realize (m + 2) (u - v)‖ := by
    calc
      _ ≤ transportConstant m * (‖realize (m + 2) u‖ + ‖realize (m + 2) v‖) *
          ‖realize (m + 2) (u - v)‖ := convection_diagonal_sub_norm_le m u v
      _ ≤ transportConstant m * (M + M) * ‖realize (m + 2) (u - v)‖ := by gcongr
      _ = _ := by ring
  have hA : ‖stokes m u - stokes m v‖ ≤
      viscousConstant * ‖realize (m + 2) (u - v)‖ := by
    rw [← map_sub]
    exact stokes_norm_le m (u - v)
  have heq : SmoothFreeEvolution.rhs m ν u - SmoothFreeEvolution.rhs m ν v =
      -(ν • (stokes m u - stokes m v)) - (convection m u u - convection m v v) := by
    rw [rhs_eq, rhs_eq]
    module
  rw [heq]
  calc
    _ ≤ ‖-(ν • (stokes m u - stokes m v))‖ +
        ‖convection m u u - convection m v v‖ := norm_sub_le _ _
    _ = ν * ‖stokes m u - stokes m v‖ + ‖convection m u u - convection m v v‖ := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hν]
    _ ≤ ν * (viscousConstant * ‖realize (m + 2) (u - v)‖) +
        (2 * transportConstant m * M) * ‖realize (m + 2) (u - v)‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hA hν) hB
    _ = _ := by unfold lipschitzConstant; ring

theorem rhs_norm_le (m : ℕ) {ν M : ℝ} (hν : 0 ≤ ν)
    (u : SmoothField) (hu : ‖realize (m + 2) u‖ ≤ M) :
    ‖SmoothFreeEvolution.rhs m ν u‖ ≤ residualConstant m ν M := by
  have h := norm_smallResidual_le m u (smooth u) (periodic u)
    (δ := 1) zero_le_one hν hu
  have heq : SmoothFreeEvolution.rhs m ν u =
      -(ν • viscousSobolev m u (smooth u) (periodic u) +
        selfConvection m u (smooth u) (periodic u)) := by
    unfold SmoothFreeEvolution.rhs
    module
  rw [heq, norm_neg]
  simpa only [smallResidual, one_smul, one_mul] using h

theorem forced_rhs_eq (m : ℕ) (ν : ℝ) (u f : SmoothField) :
    PhysicalControlReachability.rhs m ν u f =
      SmoothFreeEvolution.rhs m ν u + projection (m : ℝ) (realize m f) := by
  unfold PhysicalControlReachability.rhs SmoothFreeEvolution.rhs
  module

end FlowAnalysis.PhysicalDriftLipschitz
