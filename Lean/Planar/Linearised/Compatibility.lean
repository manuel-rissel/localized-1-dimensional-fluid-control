module

public import Planar.Linearised.Equation

/-! # Consistency of the mild equation under a change of space -/

@[expose] public noncomputable section
namespace Planar.Linearised.Kernel
open Set MeasureTheory
variable {S : ℝ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
local notation "I" => Time S
set_option maxHeartbeats 800000

/-- A continuous linear map intertwining transport and the perturbation
also intertwines the entire forced evolution. No injectivity is needed. -/
theorem map_run (U : Kernel S E) (V : Kernel S F) (N : Perturbation S E) (P : Perturbation S F)
    (J : E →L[ℝ] F)
    (hU : ∀ t s x, J (U.op t s x) = V.op t s (J x))
    (hN : ∀ t x, J (N.op t x) = P.op t (J x))
    (x : E) (y : F) (g : C(I,E)) (f : C(I,F)) (hx : J x = y)
    (hg : ∀ t, J (g t) = f t) (s t : I) :
    J (U.run N x g (s,t)) = V.run P y f (s,t) := by
  let w := fun a => U.run N x g (s,a)
  have hw : U.Mild N x g s w := U.equation_A_17 _ _ _ s
  have hn : Continuous (fun a => N.op a (w a)) :=
    N.strong.comp (continuous_id.prodMk hw.1)
  have h : V.Mild P y f s (fun a => J (w a)) := by
    refine ⟨J.continuous.comp hw.1,?_⟩
    intro a
    dsimp only
    rw [hw.2 a,map_sub,map_add,hU,hx,
      ← J.intervalIntegral_comp_comm ((U.carry_continuous a g.continuous).intervalIntegrable _ _),
      ← J.intervalIntegral_comp_comm ((U.carry_continuous a hn).intervalIntegrable _ _)]
    simp only [carry,hU,hg,hN]
    rfl
  exact congrFun (h.unique (V.equation_A_17 P y f s)) t

end Planar.Linearised.Kernel
