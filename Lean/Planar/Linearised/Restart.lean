module

public import Planar.Linearised.Equation

/-! # Restart, inverse and conserved quantities for the scalar evolution -/
@[expose] public noncomputable section
namespace Planar.Linearised.Kernel
open Set Filter MeasureTheory
open scoped Interval Topology
variable {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => Time S
variable {U : Kernel S E} {N : Perturbation S E} {s : Time S} {x : E} {g : C(Time S,E)} {w : Time S → E}
set_option maxHeartbeats 1300000

/-- The transport law for all triples, without an order restriction. -/
structure Transport (U : Kernel S E) : Prop where
  diag : ∀ t x, U.op t t x = x
  comp : ∀ t r s x, U.op t r (U.op r s x) = U.op t s x

omit [CompleteSpace E] in
theorem Mild.initial (h : U.Mild N x g s w) (hu : U.Transport) : w s = x := by
  simpa [hu.diag] using h.2 s

private theorem split (hu : U.Transport) (s a t : I) {v : I → E} (hv : Continuous v) :
    (∫ r in (s:ℝ)..(t:ℝ), U.carry t v r) =
      U.op t a (∫ r in (s:ℝ)..(a:ℝ), U.carry a v r) +
        ∫ r in (a:ℝ)..(t:ℝ), U.carry t v r := by
  rw [← (U.op t a).intervalIntegral_comp_comm ((U.carry_continuous a hv).intervalIntegrable _ _)]
  have he (r : ℝ) : U.op t a (U.carry a v r) = U.carry t v r := hu.comp _ _ _ _
  simp_rw [he]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((U.carry_continuous t hv).intervalIntegrable _ _)
    ((U.carry_continuous t hv).intervalIntegrable _ _)).symm

theorem Mild.restart (h : U.Mild N x g s w) (hu : U.Transport) (a : I) :
    U.Mild N (w a) g a w := by
  refine ⟨h.1,fun t => ?_⟩
  have hc : Continuous (fun r => N.op r (w r)) :=
    N.strong.comp (continuous_id.prodMk h.1)
  conv_lhs => rw [h.2 t,split hu s a t g.continuous,split hu s a t hc]
  conv_rhs => lhs; lhs; rhs; rw [h.2 a]
  rw [map_sub,map_add,hu.comp]
  abel

theorem run_restart (hu : U.Transport) (N : Perturbation S E) (x : E) (g : C(I,E))
    (s a t : I) : U.run N (U.run N x g (s,a)) g (a,t) = U.run N x g (s,t) :=
  congrFun ((U.equation_A_17 N _ g a).unique ((U.equation_A_17 N x g s).restart hu a)) t

theorem run_inverse (hu : U.Transport) (N : Perturbation S E) (x : E) (s t : I) :
    U.run N (U.run N x 0 (s,t)) 0 (t,s) = x := by
  rw [run_restart hu]
  exact (U.equation_A_17 N x 0 s).initial hu

/-- Preservation of a continuous scalar functional by the homogeneous
evolution when the transport preserves it and the perturbation has
zero pairing with it. -/
theorem run_conservation (U : Kernel S E) (N : Perturbation S E) (L : E →L[ℝ] ℝ)
    (hU : ∀ r t v, L (U.op r t v) = L v) (hN : ∀ t v, L (N.op t v) = 0)
    (x : E) (s t : I) : L (U.run N x 0 (s,t)) = L x := by
  have h := U.equation_A_17 N x 0 s
  have hc : Continuous (fun r => N.op r (U.run N x 0 (s,r))) := N.strong.comp (continuous_id.prodMk h.1)
  have hi := (U.carry_continuous t hc).intervalIntegrable (μ := volume) s t
  have he := congrArg L (h.2 t)
  rw [map_sub,map_add,hU,← L.intervalIntegral_comp_comm hi] at he
  simpa [carry,hU,hN] using he

theorem run_fixed (U : Kernel S E) (N : Perturbation S E) (x : E)
    (hU : ∀ t s, U.op t s x = x) (hN : ∀ t, N.op t x = 0) (s t : I) :
    U.run N x 0 (s,t) = x := by
  have h : U.Mild N x 0 s (fun _ => x) :=
    ⟨continuous_const,fun _ => by simp [carry,hU,hN]⟩
  exact congrFun ((U.equation_A_17 N x 0 s).unique h) t

end Planar.Linearised.Kernel
