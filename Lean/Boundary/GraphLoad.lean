module

public import Boundary.ScalarCancellation
public import Boundary.PoissonOrders

/-!
# The Dirichlet scalar as a first-order Poisson load

Transport the weak gradient to Euclidean coordinates. The Poisson load
has the opposite sign, so negate the resulting Sobolev function.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Spatial
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev

theorem DirichletGraph.load {Ω : Set Plane} {z : Scalar Ω} {G : H Ω}
    (hg : DirichletGraph z G) (ho : IsOpen Ω) :
    ∃ Z : W^{1,2}(region Ω),
      ((Z : WkpAmbientOn 2 1 2 (region Ω)) (baseIndex 2 1) : DerivLp 2 2 (region Ω)) =
        euclidLoad ho z := by
  obtain ⟨U,hU,_⟩ := exists_of_weakGradient
    ((Lp.memLp z).comp_measurePreserving (inverse_volume ho))
    (velocity_memLp ho G) (hg.weak_gradient ho)
  refine ⟨-U,?_⟩
  change -(U.val (baseIndex 2 1)) =
    -Lp.compMeasurePreserving vectorEquiv.symm (inverse_volume ho) z
  exact congrArg Neg.neg (Lp.ext (hU.trans (Lp.coeFn_compMeasurePreserving z (inverse_volume ho)).symm))

end LocalizedBoundary.Spatial
