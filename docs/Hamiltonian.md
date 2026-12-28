# Section 12. From local swaps to spatial averages

The theorem [`Hamilton.averaging`](../Lean/SingleControl/Hamiltonian.lean) applies to every admissible domain. For any essentially bounded measurable nonnegative kernel with both marginal integrals one, it constructs the associated contraction on vorticities and identifies its values almost everywhere by the integral formula. On any compact set of incoming $L^2$ vorticities, a **single** composition of smooth Hamiltonian motions gives the desired accuracy after velocity reconstruction. An inverse is supplied as well. The compositions are represented on the plane and applied on the fluid domain. Only values in the domain enter the assertion.

## Local interchange

In [Interchange](../Lean/SingleControl/Interchange.lean), `Allowed` consists of the identity and compositions of flows of smooth streams supported compactly in the domain. The vector fields agree with the stream fields on the closure and use a smooth extension outside. `Allowed.area` gives area preservation and `Allowed.inverse` constructs a two-sided inverse. The proof of `Box.reflect` follows the rounded rectangles in the manuscript.

* [FlowClock](../Lean/SingleControl/FlowClock.lean) identifies the trajectory after changing its time parameter. Pulling back by the elapsed time gives zero derivative.
* [Angular](../Lean/SingleControl/Angular.lean) computes the angular derivative by a determinant and the radial derivative of the stream. [Levels](../Lean/SingleControl/Levels.lean) uses the parametrization $o+r(t)(a\cos t,b\sin t)$, where $r(t)^2=e/F(t)$ and $F$ is the energy on the unit ellipse. On a homogeneous level $e$ the clock rate is $ab/(2F(t))$. It is independent of $e$ and has period $\pi$. This gives the same half-turn time for every level in the band.
* [Rounded](../Lean/SingleControl/Rounded.lean) specializes the argument to the sum of two even powers raised to the reciprocal power $1/m$. [BoxCutoff](../Lean/SingleControl/BoxCutoff.lean) uses smooth restriction on a compact band strictly inside the rectangle and away from the center. [Spin](../Lean/SingleControl/Spin.lean) proves the half-turn on that band.
* [FailureArea](../Lean/SingleControl/FailureArea.lean) shrinks the lower cutoff and sends the integer exponent to infinity. Each point of the open rectangle except its center eventually belongs to the band. Dominated convergence makes the omitted area arbitrarily small.

## From two squares to a domain

The [connected core construction](Core.md) selects the coarse squares. [SquarePair](../Lean/SingleControl/SquarePair.lean) and [Labels](../Lean/SingleControl/Labels.lean) identify the permutation induced by central reflection, allowing for the grid lines, which are null. [GridPaths](../Lean/SingleControl/GridPaths.lean) proves connectivity after refinement. [Subdivision](../Lean/SingleControl/Subdivision.lean) proves that the half-open cells subdivide without overlaps or gaps. [Tiling](../Lean/SingleControl/Tiling.lean) supplies the hypotheses for the [operator approximation](Steering.md) at every scale.

## Application and scope

The theorem [hamiltonian_reset](../Lean/SingleControl/HamiltonReset.lean) applies the [timed reset estimate](ResetEvolution.md) to this class of maps with no remaining tiling hypothesis. It chooses operations and tolerances uniformly for a compact family of velocities and forces. The conclusion concerns evolutions whose updates meet the specified timing and velocity bounds.

Realization of these updates by the one wall signal requires the interior rearrangement lemma of Section 11. The spatial approximation itself gives no wall control.
