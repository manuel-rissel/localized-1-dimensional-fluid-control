module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.WeakTest
public import ControlFoundations.TestDiffusion
public import ControlFoundations.TestTransport

/-!
# The integrated momentum identity

We test at positive times, transfer the derivatives to the test field,
and use the time integral of the tested equation, which is valid down
to the initial L² trace.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.WeakTest
open Set MeasureTheory FlowAnalysis Registry PeriodRealSobolev
open PeriodWeakTimeIntegral EnergyClass

attribute [local irreducible] TorusSobolev.HasOrder

variable {r ν T : ℝ} {E : Submodule ℝ V} {x : Space period_pos ((0 : ℕ) : ℝ)}
  {y : Space period_pos r}
  (w : PeriodRoughTrajectories.Trajectory period_pos r ν E T x y)

theorem tested_eq (φ : C(Torus,Plane)) (hφ : IsSmooth φ)
    (hd : ∀ p, divergence (lift φ) p = 0) {t : ℝ} (ht : 0 < t) :
    testedRHS ν (state w t) (force w t) φ = testedRhs w (spatial φ hφ) t := by
  let v := spatial φ hφ
  have hdiv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0 := hd
  have hD := TestDiffusion.identity (w.smoothState t) v
  have hB := TestTransport.identity (w.smoothState t) v (w.state_divergence t ht)
  have hq : PeriodGeometry.quotient period_pos v = φ := quotient_spatial φ hφ
  rw [hq] at hD hB
  change _ = testedRhs w v t
  rw [testedRhs, PeriodRoughTrajectories.rhs, map_sub, map_sub, map_smul, smul_eq_mul,
    test_project v hdiv, test_project v hdiv, test_eq, test_eq, test_eq,
    realize_underlying, realize_underlying, realize_underlying]
  rw [testedRHS,state_eq w ht,toL2_spatial φ hφ,hD,hB]
  exact (sub_eq_add_neg _ _).symm

theorem momentum : Registry.Momentum ν T (state w) (force w) := by
  intro φ hφ hd
  let v := spatial φ hφ
  have hdiv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0 := hd
  have htest (t : ℝ) : pairing (state w t) (toL2 φ) = testPair period_pos v (w.state t) := by
    rw [toL2_spatial φ hφ,test_eq]
    rfl
  constructor
  · apply (testedRhs_integrableOn w v hdiv).congr
    filter_upwards [ae_positive T] with t ht
    exact (tested_eq w φ hφ hd ht).symm
  intro t ht
  have hi : (∫ s in (0 : ℝ)..t, testedRHS ν (state w s) (force w s) φ) =
      ∫ s in (0 : ℝ)..t, testedRhs w v s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with s hs
    rw [uIoc_of_le ht.1] at hs
    exact tested_eq w φ hφ hd hs.1
  rw [htest,htest,hi,integral_testedRhs_eq w v hdiv ht,w.initial]
  abel

theorem solution (hν : 0 < ν) : Registry.Solution ν T x.val (force w) (state w) :=
  solution_of_momentum w hν (momentum w)

end ControlFoundations.WeakTest
