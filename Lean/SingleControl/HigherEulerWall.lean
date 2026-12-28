module
public import SingleControl.HigherEulerSolve
public import Planar.Linearised.WallHierarchy

/-! Physical reconstruction, comparison with continuous-source solutions,
and Sobolev bounds for general Bochner integrable sources. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Planar.Linearised Set Filter MeasureTheory
open scoped Interval Topology
variable {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => Time S
variable {U : Kernel S E} {N : Perturbation S E} {g : ℝ → E} {x : E} {s t : Time S}

theorem Mild.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : Kernel S F} {P : Perturbation S F} {w : Time S → E}
    (h : Mild U N x g s w) (hg : IntegrableOn g (Icc 0 S)) (J : E →L[ℝ] F)
    (hU : ∀ t s x, J (U.op t s x) = V.op t s (J x))
    (hN : ∀ t x, J (N.op t x) = P.op t (J x)) :
    Mild V P (J x) (fun r => J (g r)) s (fun t => J (w t)) := by
  have hn : Continuous (fun a => N.op a (w a)) := N.strong.comp (continuous_id.prodMk h.1)
  refine ⟨J.continuous.comp h.1,fun t => ?_⟩
  dsimp only
  rw [h.2 t,map_sub,map_add,hU,
    ← J.intervalIntegral_comp_comm (between_int (source_int U hg t) s t),
    ← J.intervalIntegral_comp_comm ((U.carry_continuous t hn).intervalIntegrable _ _)]
  simp only [source,Kernel.carry,hU,hN]
  rfl

theorem run_continuous_input (hu : U.Transport) (N : Perturbation S E) (x : E)
    (f : C(I,E)) (hg : IntegrableOn g (Icc 0 S))
    (h : ∀ t : I, g t = f t) (s t : I) :
    run hu N x hg (s,t) = U.run N x f (s,t) := by
  have hw : Mild U N x g s (fun r => U.run N x f (s,r)) := by
    obtain ⟨hc,he⟩ := U.equation_A_17 N x f s
    refine ⟨hc,fun r => (he r).trans ?_⟩
    congr 2
    apply intervalIntegral.integral_congr
    intro v hv
    rw [source,Kernel.carry,← h,U.between s r hv]
  exact congrFun ((mild hu N x hg s).unique hw) t

end SingleControl.HigherEuler
end

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Set Filter MeasureTheory Planar.Linearised Planar.Linearised.Wall
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open scoped Topology Interval ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
local notation "I" => Time S

variable {m : ℕ} {g : ℝ → State dom m}

def solution (x : State dom m) (hg : IntegrableOn g (Icc 0 S)) :
    C(I × I, State dom m) :=
  run (A.spatial_laws m) (A.correction hv m) x hg

theorem solution_mild (x : State dom m) (hg : IntegrableOn g (Icc 0 S)) (s : I) :
    Mild (A.spatial m) (A.correction hv m) x g s (fun t => solution A hv x hg (s,t)) :=
  mild _ _ _ _ s

theorem solution_scalar (x : State dom m) (hg : IntegrableOn g (Icc 0 S)) (s : I) :
    Mild A.flow.transport A.N (scalar dom m x) (fun r => scalar dom m (g r)) s
      (fun t => scalar dom m (solution A hv x hg (s,t))) :=
  (solution_mild A hv x hg s).map hg (scalar dom m)
    (A.spatial_scalar m) (A.correction_scalar hv m)

theorem consistent (x : State dom m) (hg : IntegrableOn g (Icc 0 S))
    (f : C(I,State dom m)) (he : ∀ t : I, g t = f t) (s t : I) :
    solution A hv x hg (s,t) = A.higher hv m x f (s,t) :=
  run_continuous_input _ _ _ f hg he s t

theorem estimate_Hm (x : State dom m) (hg : IntegrableOn g (Icc 0 S)) (s t : I)
    (hst : s ≤ t) :
    ‖solution A hv x hg (s,t)‖ ≤
      (Real.exp ((A.spatial m).bound * (A.correction hv m).bound * S) * (A.spatial m).bound) *
        (‖x‖ + ∫ r in (s:ℝ)..(t:ℝ), ‖g r‖) := by
  have h : (s:ℝ) ≤ t := hst
  rw [intervalIntegral.integral_of_le h,← uIoc_of_le h]
  exact estimate _ _ x hg s t

end SingleControl.HigherEuler
