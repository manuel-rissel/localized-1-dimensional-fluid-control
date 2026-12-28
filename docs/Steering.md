# From pulse ages to the averaging step

These results cover individual steps of Section 12. [JointWall](JointWall.md) connects the estimates to simultaneous approximation for the positive inlet profile.

## Reset

[ResetSpectrum.lean](../Lean/SingleControl/ResetSpectrum.lean) proves the interpolation inequality on bounded open subsets of the plane. The negative Sobolev norm is the $L^2$ norm of the gradient of the weak Dirichlet Poisson solution.

* `no_constant` shows that a constant in the zero-trace graph vanishes. Integration by parts against the Laplacians of compactly supported tests makes its gradient orthogonal to every test gradient. The Poincaré estimate then gives zero.
* `unbounded` uses the Dirichlet eigenfunction expansion. Uniformly bounded energies of all finite truncations would put the nonzero constant in the graph.
* `constant_estimate` selects a finite set of modes with large energy on the constant. It controls the constant coefficient by a small multiple of the gradient norm and a fixed multiple of the negative norm of the error.
* `interpolation` tests the Poisson equation with the original zero-trace function. It gives the estimate simultaneously for every constant, hence also for the infimum over constants.

The manuscript passes to a subsequence by compactness. This spectral proof uses the same compact Dirichlet inverse. [The timed reset](ResetEvolution.md) and [the physical implementation](JointWall.md) explain how the averaging operations are used.

## Injection

[Ages.lean](../Lean/SingleControl/Ages.lean) starts with distinct positive ages, positive moment factors and a common profile of nonzero mass. The ideal matrix factors into two invertible diagonal matrices and a transposed Vandermonde matrix. `stable` proves a common linear bound for the inverse solutions in a neighbourhood of any invertible pairing matrix.

[Bumps.lean](../Lean/SingleControl/Bumps.lean) constructs nonnegative smooth unit-mass functions supported arbitrarily close to the chosen ages in $(0,1)$. `smooth_choice` proves that a single width works for all rows and columns. The integrals over the real line coincide with the integrals over $(0,1)$ by support.

[Average.lean](../Lean/SingleControl/Average.lean) uses the constant as coordinate zero. Each other function in the two lists has integral zero. The measure is the original spatial measure and $A$ is its total mass. The hypotheses bound the nonconstant terms so that $nWH\leq 1$. The two marginal integrals of the kernel are one and every entry is nonnegative. `recover` solves the actual finite pairing system and proves exact recovery of each linear combination of target functions.

[Contraction.lean](../Lean/SingleControl/Contraction.lean) proves the mean identity and $L^2$ contraction by integrating the square inequality. `packet_error` bounds the error after averaging by the norm of the residual in the incident vorticity.

[InjectCompact.lean](../Lean/SingleControl/InjectCompact.lean) proves `compact_injection` on an interval of length $r^2$. The nonlinear solution stays within $\varepsilon$ of a passive wall solution throughout the interval for sufficiently small $r$, uniformly over a compact set of translated forces. The passive path must start at zero and satisfy the `Bounded` and `Mixed` estimates, with mixed bound $B\sqrt r$. The initial vorticity norm is at most $\min(1,\varepsilon/2)$.

[Short injection](Injection.md) constructs the physical heat solutions for the specified smooth windows. [The physical steering proof](JointWall.md) implements the trace and the averaging maps with the permitted single signal.

## Reset by ideal averaging

[ResetTime.lean](../Lean/SingleControl/ResetTime.lean) integrates the spectral estimate. [ResetMesh.lean](../Lean/SingleControl/ResetMesh.lean) bounds the terminal energy using a final interval with low forcing cost. [ForceTail.lean](../Lean/SingleControl/ForceTail.lean) chooses this interval uniformly for compact families in time-dependent $L^2$.

[ResetEvolutionMesh.lean](../Lean/SingleControl/ResetEvolutionMesh.lean) constructs successive free evolutions with an orthogonal projection onto the constants between steps. [ResetEvolutionUniform.lean](../Lean/SingleControl/ResetEvolutionUniform.lean) controls the deviations and dissipation across all steps. The theorem [ideal_mesh](../Lean/SingleControl/ResetEvolutionThreshold.lean) gives existence and the terminal estimate for sufficiently fine partitions under a uniform energy bound and a bound on the cost over the final interval. It allows every mesh with the stated equations. Implementing the projections with the scalar wall control is still open.

## Rearrangement on a grid

* [Grid.lean](../Lean/SingleControl/Grid.lean) completes a substochastic matrix using the product of the row and column deficits. It also covers the zero-deficit case.
* [Slots.lean](../Lean/SingleControl/Slots.lean) realizes integer lower quotas by a permutation. It embeds prescribed pairs of slots on both sides, then extends the resulting bijection on subsets.
* [Rounding.lean](../Lean/SingleControl/Rounding.lean) bounds every error in the resulting fractions by the number of coarse squares divided by the number of slots per square.
* [Swaps.lean](../Lean/SingleControl/Swaps.lean) chooses a square number of slots and writes the permutation as a product of adjacent swaps whenever the refined grid is connected.

## Approximation of integral operators

[AverageMotion.lean](../Lean/SingleControl/AverageMotion.lean) proves the velocity approximation for any bounded measurable nonnegative kernel with both marginal integrals one. Two geometric inputs are used. [Hamiltonian motions](Hamiltonian.md) supply both. There must be arbitrarily fine equal-area grids covering all but a small area, and the class of permitted maps must approximate each adjacent transposition on a connected refinement in measure. The class contains the identity and is closed under composition. The precise hypotheses are [Tiling](../Lean/SingleControl/GridLimit.lean) and [Refinements](../Lean/SingleControl/Refine.lean).

1. [Motions](../Lean/SingleControl/Motions.lean) bounds the error of a composition using the exceptional set for one factor and the preimage of that for the next factor. [Transition](../Lean/SingleControl/Transition.lean) passes to areas in the coarse grid.
2. [Coupling](../Lean/SingleControl/Coupling.lean) computes the missing area of the transition matrix from a joint distribution with prescribed marginals. [Discrepancy](../Lean/SingleControl/Discrepancy.lean) bounds the sum of the absolute errors in transition areas by the uncovered area plus any positive tolerance.
3. [GraphTests](../Lean/SingleControl/GraphTests.lean) proves a uniform bound for the pairing error using the oscillation of the tests on each cell. [GridLimit](../Lean/SingleControl/GridLimit.lean) gives one sequence that works simultaneously for every pair of bounded uniformly continuous functions.
4. [Transfer](../Lean/SingleControl/Transfer.lean) writes the transfer of a joint distribution as a composition of the source pullback with the adjoint of the target pullback. [GridVelocity](../Lean/SingleControl/GridVelocity.lean) uses smooth tests dense in the dual and compactness of velocity reconstruction on the given domain. [DenseInputs](../Lean/SingleControl/DenseInputs.lean) gives uniform convergence on every compact family of incident vorticities. For invertible motions the transferred vorticity is the original one composed with the inverse.
5. [GridKernel](../Lean/SingleControl/GridKernel.lean) uses the kernel as the density on the product space. [IntegralKernel](../Lean/SingleControl/IntegralKernel.lean) tests on measurable sets and proves that the resulting transfer agrees almost everywhere with the integral formula for every square-integrable input.

The theorem `reset_motion` specializes the approximation to the actual constant projection of the [ideal reset](ResetEvolution.md). It gives a single motion for all members of the input family. Constructing admissible smooth wall controls for these motions is a separate step.
