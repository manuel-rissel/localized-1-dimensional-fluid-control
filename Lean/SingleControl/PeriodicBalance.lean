module
public import SingleControl.PeriodicBalanceForce
public import Planar.Periodic.Strong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Periodic weak well-posedness with no balance hypothesis -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicBalance
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations
open RealSmoothSobolev (SmoothField realize periodic)
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open SingleControl.WeakTorus
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {T ν : ℝ} {x : L2} {f u w : ℝ → L2} {y z : ℝ → V1}
local notation "μ" => volume.restrict (Icc (0:ℝ) T)

theorem Equation.unique (h : Equation ν T x f u y) (h' : Equation ν T x f w z)
    (hν : 0 < ν) (hT : 0 < T) (hf : MemLp f 2 μ) :
    EqOn u w (Icc 0 T) ∧ y =ᵐ[μ] z := by
  obtain ⟨P,hP,hp⟩ := real_projection
  have hq := P.comp_memLp' hf
  have ha := (h.force_congr (g := P ∘ f) (fun t => hp (f t))).solution hT hq
  have hb := (h'.force_congr (g := P ∘ f) (fun t => hp (f t))).solution hT hq
  have he := Planar.Periodic.order_one_unique hν hT (square hq)
    (.of_forall fun t => hP (f t)) ha hb
  refine ⟨he,?_⟩
  filter_upwards [h.energy.2,h'.energy.2,ae_restrict_mem measurableSet_Icc] with t hu hw ht
  exact Subtype.ext (Subtype.ext (hu.trans ((he ht).trans hw.symm)))

/-- The full L² force may have nonzero divergence and nonzero mean. Each
solution in the manuscript's weak sense is uniquely determined, has the
automatic energy identity, and is regular on every delayed interval. -/
theorem well_posed (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x) (hf : MemLp f 2 μ) :
    ∃ u y, Equation ν T x f u y ∧ Solution ν T x f u ∧ DelayedBounds.Regular 1 T u ∧
      ∀ w z, Equation ν T x f w z → EqOn u w (Icc 0 T) ∧ y =ᵐ[μ] z := by
  obtain ⟨P,hP,hp⟩ := real_projection
  have hq := P.comp_memLp' hf
  obtain ⟨v,hv,hreg⟩ := Planar.Periodic.order_one_regular_solution hν hT hx
    (square hq) (.of_forall fun t => hP (f t))
  obtain ⟨r,hr⟩ := (solution_iff hT hq).mp hv
  have he := hr.force_congr (g := f) (fun t a ha => (hp (f t) a ha).symm)
  exact ⟨v,r,he,he.solution hT hf,hreg,fun _ _ h' => he.unique h' hν hT hf⟩

end SingleControl.PeriodicBalance
