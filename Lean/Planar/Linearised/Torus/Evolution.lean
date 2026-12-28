module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Profile

/-! # Real L² solutions of (A.17) for a time-dependent multiple of a profile -/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Profile

open Set Filter MeasureTheory ControlFoundations.Registry
open scoped Interval Topology
variable {S : ℝ} (P : Profile S)
set_option maxHeartbeats 1200000

/-- Initial time first, as in Kernel.run. -/
def evolution (w : Scalar) (g : C(Time S, Scalar)) : C(Time S × Time S, Scalar) :=
  P.flow.transport.run (perturbation P.path) w g

theorem transport_ae (t s : Time S) (w : Scalar) :
    ⇑(P.flow.transport.op t s w) =ᵐ[haar] ⇑w ∘ P.point s t :=
  P.flow.formula t s w

theorem transport_isometry (t s : Time S) (w : Scalar) :
    ‖P.flow.transport.op t s w‖ = ‖w‖ := P.flow.isometry t s w

/-- Both time orientations, including t = s. -/
theorem equation_A_17 (w : Scalar) (g : C(Time S, Scalar)) (s : Time S) :
    P.flow.transport.Mild (perturbation P.path) w g s (fun t => P.evolution w g (s,t)) :=
  P.flow.transport.equation_A_17 _ w g s

theorem existsUnique_mild (w : Scalar) (g : C(Time S, Scalar)) (s : Time S) :
    ∃! v : Time S → Scalar, P.flow.transport.Mild (perturbation P.path) w g s v := by
  refine ⟨_, P.equation_A_17 w g s, fun v hv => ?_⟩
  exact hv.unique (P.equation_A_17 w g s)

theorem initial (w : Scalar) (g : C(Time S, Scalar)) (s : Time S) :
    P.evolution w g (s,s) = w := (P.equation_A_17 w g s).initial P.flow.laws

theorem strong (w : Scalar) (g : C(Time S, Scalar)) :
    Continuous (fun p : Time S × Time S => P.evolution w g p) := (P.evolution w g).continuous

/-- Equation (4.5) with actual Lebesgue-volume L² norms. -/
theorem linearized_source_estimate (w : Scalar) (g : C(Time S, Scalar)) (s t : Time S) (hst : s ≤ t) :
    period * ‖P.evolution w g (s,t)‖ ≤ Real.exp ((perturbation P.path).bound * S) *
      (period * ‖w‖ + ∫ r in (s:ℝ)..(t:ℝ), period * ‖g (P.flow.transport.clip r)‖) := by
  have he := P.flow.transport.linearized_source_estimate (perturbation P.path) w g s t hst
  rw [show P.flow.transport.bound = 1 from rfl, one_mul, mul_one] at he
  rw [intervalIntegral.integral_const_mul, ← mul_add, mul_left_comm _ period]
  exact mul_le_mul_of_nonneg_left he period_pos.le

theorem restart (w : Scalar) (g : C(Time S, Scalar)) (s r t : Time S) :
    P.evolution (P.evolution w g (s,r)) g (r,t) = P.evolution w g (s,t) :=
  Kernel.run_restart P.flow.laws (perturbation P.path) w g s r t

theorem inverse (w : Scalar) (s t : Time S) :
    P.evolution (P.evolution w 0 (s,t)) 0 (t,s) = w :=
  Kernel.run_inverse P.flow.laws (perturbation P.path) w s t

theorem conservation (w : Scalar) (s t : Time S) :
    (∫ q, P.evolution w 0 (s,t) q ∂haar) = ∫ q, w q ∂haar :=
  preserved_integral P.flow P.path w s t

theorem fixed (c : ℝ) (s t : Time S) :
    P.evolution (Lp.const 2 haar c) 0 (s,t) = Lp.const 2 haar c :=
  preserved_constant P.flow P.path c s t

end Planar.Linearised.Periodic.Profile
