module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.EnergyConvergence
public import ControlFoundations.WeakMomentum

/-!
# Testing against smooth reference trajectories

The reference velocity is rescaled from the unit cell to the physical
torus. At each time in the closed interval it gives an admissible spatial
test for the weak equation. We also identify its strong L² derivative.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyComparison

open Set FlowAnalysis Registry PhysicalObservations RealSmoothSobolev
open PhysicalForcedReference EnergyApproximation

attribute [local irreducible] TorusSobolev.HasOrder

variable {ν T : ℝ} (v : Reference (ν / period ^ 2) T)

/-- Physical representative of a spatial slice of a reference solution. -/
def testV (s : ℝ) : C(Torus, Registry.Plane) :=
  PeriodGeometry.quotient period_pos (PeriodGeometry.rescale period_pos (v.state s))

theorem lift_testV (s : ℝ) :
    lift (testV v s) = (PeriodGeometry.rescale period_pos (v.state s) :
      Registry.Plane → Registry.Plane) :=
  funext (PeriodGeometry.quotient_toTorus period_pos _)

theorem testV_smooth (s : ℝ) : IsSmooth (testV v s) := by
  rw [IsSmooth, lift_testV]
  exact (PeriodGeometry.rescale period_pos (v.state s)).property.1

theorem testV_div (s : ℝ) (hs : s ∈ Icc 0 T) :
    ∀ p, Registry.divergence (lift (testV v s)) p = 0 := by
  intro p
  rw [lift_testV]
  exact (PeriodDifferential.divergence_rescale period_pos (v.state s) p).trans
    (v.divergence s hs _)

theorem toL2_testV (s : ℝ) : toL2 (testV v s) = velocity v s :=
  EnergyRegistry.toL2_quotient _

theorem velocity_hasDerivAt (s : ℝ) (hs : s ∈ Icc 0 T) :
    HasDerivAt (velocity v) (realization 0
      (PhysicalControlReachability.rhs 0 (ν / period ^ 2) (v.state s) (field v.force s))) s := by
  have he : velocity v = (realization 0) ∘ (fun t => realize 0 (v.state t)) :=
    funext fun t => (realization_realize 0 (v.state t)).symm
  rw [he]
  exact (realization 0).hasFDerivAt.comp_hasDerivAt s (v.hasDerivAt 0 s hs)

end ControlFoundations.EnergyComparison
