module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Hierarchy
public import Planar.Linearised.Torus.ReconstructionFamily

/-! # Uniform estimates and spatial smoothness in physical variables -/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space)
open scoped ContDiff
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
variable {w : Scalar} {g : C(Time S,Scalar)}
local notation "I" => Time S
set_option maxHeartbeats 950000

theorem transport_bound (m : ℕ) (hw : Regular m w) (t s : I) :
    hsNorm m (encode (A.flow.transport.op t s w)) ≤
      (A.transport m).bound * hsNorm m (encode w) := by
  let T := A.transport m
  have he := A.transport_scalar m t s hw.up
  rw [hw.scalar_up] at he
  rw [← he,← hw.norm_up,mul_left_comm _ period]
  exact (scalar_norm_le m _).trans (mul_le_mul_of_nonneg_left
    (((T.op t s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (T.estimate t s) (norm_nonneg _))) period_pos.le)

theorem nonlocal_bound (m : ℕ) (hw : Regular m w) (t : I) :
    hsNorm m (encode ((perturbation A.path).op t w)) ≤
      (correction A.path m).bound * hsNorm m (encode w) := by
  let N := correction A.path m
  have he := correction_physical A.path m t hw.up
  rw [hw.scalar_up] at he
  rw [← he,physical_norm,← hw.norm_up,mul_left_comm _ period]
  exact mul_le_mul_of_nonneg_left (((N.op t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (N.estimate t) (norm_nonneg _))) period_pos.le

/-- The constant is independent of both initial and final times. -/
def bound (m : ℕ) :=
  Real.exp ((A.transport m).bound * (correction A.path m).bound * S) * (A.transport m).bound

/-- Equation (4.5) at every integer order in the physical norm. -/
theorem estimate_Hs (m : ℕ) (hw : Regular m w) (hg : ContinuousHs m g)
    (s t : I) (hst : s ≤ t) :
    hsNorm m (encode (A.solution w g (s,t))) ≤ A.bound m *
      (hsNorm m (encode w) + ∫ r in (s:ℝ)..(t:ℝ),
        hsNorm m (encode (g (A.flow.transport.clip r)))) := by
  have he := (A.transport m).linearized_source_estimate (correction A.path m) hw.up hg.up s t hst
  have hq (r : ℝ) : hsNorm m (encode (g (A.flow.transport.clip r))) =
      period * ‖hg.up ((A.transport m).clip r)‖ := (hg.1 _).norm_up.symm
  rw [← A.higher_scalar m hw hg s t]
  simp_rw [hq]
  rw [intervalIntegral.integral_const_mul,← hw.norm_up,← mul_add,mul_left_comm _ period]
  exact (scalar_norm_le m _).trans (mul_le_mul_of_nonneg_left he period_pos.le)

/-- A common representative, smooth in space, with all spatial
derivatives jointly continuous in the two times and the point. -/
theorem spatial_smooth (hw : ∀ m, Regular m w) (hg : ∀ m, ContinuousHs m g) :
    ∃ f : C(I × I,C(Torus,ℝ)), (∀ p, ⇑(f p) =ᵐ[haar] ⇑(A.solution w g p)) ∧
      (∀ p, ContDiff ℝ ∞ (scalarLift (f p))) ∧
      ∀ js : List (Fin 2), Continuous (fun p : (I × I) × Plane =>
        spatialWord js (scalarLift (f p.1)) p.2) :=
  reconstruct_family (A.solution w g)
    (fun m => ⟨A.higher m (hw m) (hg m),fun p => A.higher_scalar m (hw m) (hg m) p.1 p.2⟩)

end Planar.Linearised.Periodic.Operators
