# Sections 8 and 11. Cuts and Lie brackets

The results below concern the transport maps and their action on vorticity. A further implication is needed to obtain these maps as limits of solutions of the single-signal boundary problem.

## The last passage

[Cut](../Lean/SingleControl/Cut.lean) uses a smooth autonomous flow with a bounded velocity and unit absolute Jacobian. It defines the initial set by survival throughout the time interval and the terminal set by survival backwards. `image` proves that the forward flow carries one set onto the other. `compact` gives compactness of the closed-domain version. `eventually_mem` shows that every interior point belongs to the terminal set for all sufficiently short passages.

[Passage](../Lean/SingleControl/Passage.lean) acts by pullback on the active set and by zero elsewhere. The back map must preserve area on the plane and take active points into the domain. Its restriction to the preimage of the domain shows that the pullback is independent of all choices of representatives and defines a linear contraction on vorticities.

[PassageLimit](../Lean/SingleControl/PassageLimit.lean) proves strong convergence uniformly over a compact set of inputs, provided the active sets eventually agree pointwise almost everywhere and the back maps converge on the limiting active set. The proof uses dominated convergence on smooth tests and the contraction bound. [VanishingCut](../Lean/SingleControl/VanishingCut.lean) applies this to the last cut after a finite composition of Hamiltonian motions. The limiting map is the full pullback.

## Four-leg construction

Use the convention $[U,V]=DV\,U-DU\,V$. The flow of $U$ acts first. Then come $V,-U,-V$ for the same time $s$.

1. [FlowJet](../Lean/SingleControl/FlowJet.lean) computes the first derivative and diagonal second derivative at time zero. [Legs](../Lean/SingleControl/Legs.lean) propagates both derivatives through composition. The first derivative of the four-leg word vanishes and its second derivative is $2[U,V]$.
2. [Cubic](../Lean/SingleControl/Cubic.lean) bounds the third time derivative on compact sets and uses Taylor's formula. The word differs from $x+s^2[U,V]\left(x\right)$ by at most a constant times $s^3$. [SquareFlow](../Lean/SingleControl/SquareFlow.lean) gives a comparable estimate on the target flow at time $s^2$.
3. [OneStep](../Lean/SingleControl/OneStep.lean) allows a discrepancy between the bracket and the desired vector field along the reference path. [Accumulation](../Lean/SingleControl/Accumulation.lean) and [Iterate](../Lean/SingleControl/Iterate.lean) track the resulting errors up to the last step. The induction only needs local estimates within a fixed distance of the target path.
4. [BracketLimit](../Lean/SingleControl/BracketLimit.lean) takes $s=\sqrt{T/n}$ when the fields agree along the target paths and proves uniform convergence at all the grid times. [Excursions](../Lean/SingleControl/Excursions.lean) bounds the intermediate displacements. The theorem [safe_word](../Lean/SingleControl/SafeWord.lean) proves that every constituent motion stays in the required open set once the mesh is fine enough.

## Finite sums and approximate velocities

[Moves](../Lean/SingleControl/Words.lean) records a single finite sequence of allowed motions on a whole set, including a clearance requirement during each segment. Every source field must be the field of a smooth flow. [Generated](../Lean/SingleControl/Generated.lean) constructs a real vector space of velocities obtained at second order. It contains the commutators with both signs. Concatenation adds the velocities and retains clearance on compact sets for sufficiently short steps.

[FieldTube](../Lean/SingleControl/FieldTube.lean) compares one such scheme with a reference flow. The exponential error factor uses the Lipschitz constant of the **reference** field. This gives [realize](../Lean/SingleControl/Realize.lean) under uniform velocity approximation on compact neighbourhoods of the paths. In particular there is no need to bound the Lipschitz constants of a sequence of better and better approximants.

## Brackets of harmonic powers

[Poisson](../Lean/SingleControl/Poisson.lean) proves that the four-leg sign convention agrees with the Hamiltonian of the Poisson bracket. [ConformalPowers](../Lean/SingleControl/ConformalPowers.lean) computes the factor involving the squared modulus of the derivative. [OddPowers](../Lean/SingleControl/OddPowers.lean) generates every weighted monomial odd in the imaginary coordinate, using only brackets of length two.

The polynomial approximation proof uses the weaker regularity needed by the preceding stability estimate. The proof works on the closed upper half of a square.

1. [ChartEven](../Lean/SingleControl/ChartEven.lean) applies Stone–Weierstrass to polynomials in the first coordinate and the square of the second. These separate points on the closed half-plane.
2. [ChartPrimitive](../Lean/SingleControl/ChartPrimitive.lean) and [ChartData](../Lean/SingleControl/ChartData.lean) construct an odd polynomial with prescribed polynomial mixed derivative and prescribed polynomial vertical derivative along the vertical axis.
3. [ChartErrors](../Lean/SingleControl/ChartErrors.lean) uses the mean value theorem along segments. It bounds both first derivatives and the value using the two data errors and the zero trace on the horizontal axis. [ChartApprox](../Lean/SingleControl/ChartApprox.lean) gives simultaneous uniform approximation.
4. [ChartPull](../Lean/SingleControl/ChartPull.lean) and [ChartVelocity](../Lean/SingleControl/ChartVelocity.lean) transfer the approximation to velocities after a smooth coordinate change and multiplication by a weight.

## Localized harmonic fields

Theorem [Chart.rearrange](../Lean/SingleControl/Rearrange.lean) gives the geometric part of Section 11. For an open patch meeting the wall and a compact set of initial points in the closed region away from that patch, every [allowed interior rearrangement](../Lean/SingleControl/Interchange.lean) can be approximated uniformly by a common finite sequence of signed harmonic motions. One may specify an open safe set containing the interior and the initial points and avoiding the patch on the wall. The entire sequence stays there. Choose the patch with closure inside the region of available boundary traces.

We use a different proof of harmonic generation. The manuscript approximates singular harmonic powers by differentiating a Poisson kernel. Here the powers are smooth on the closed region and already have the required support on the wall.

* [SmoothPhase](../Lean/SingleControl/SmoothPhase.lean) and [SmoothDisc](../Lean/SingleControl/SmoothDisc.lean) strengthen the disc construction in the boundary library by extending the smooth primitive from the closure. [RegularDisc](../Lean/SingleControl/RegularDisc.lean) proves that the smooth coordinate is injective on the closure with nonsingular derivative.
* On the [unit disc](../Lean/SingleControl/UnitRegion.lean), take the harmonic extension of a nonnegative boundary function supported on the left semicircle. [FlatArc](../Lean/SingleControl/FlatArc.lean) constructs a holomorphic function with that imaginary part. It has positive imaginary part inside, real trace on the right semicircle and injective derivative at $1$. The last step applies the boundary Schwarz estimate to the exponential.
* [Focus](../Lean/SingleControl/Focus.lean) and [FocusInverse](../Lean/SingleControl/FocusInverse.lean) give the disc automorphisms and their inverses. [FocusUniform](../Lean/SingleControl/FocusUniform.lean) concentrates the image of a compact set missing a chosen wall point in any prescribed neighbourhood of $1$. [LocalChart](../Lean/SingleControl/LocalChart.lean) and [Localize](../Lean/SingleControl/Localize.lean) compose the three maps and extend smoothly to the plane. The resulting coordinate is one-to-one with nonsingular derivative on the required compact set. [LocalPowers](../Lean/SingleControl/LocalPowers.lean) proves harmonicity and the trace condition for the imaginary parts of all powers.
* [LinearFields](../Lean/SingleControl/LinearFields.lean), [ChartSpan](../Lean/SingleControl/ChartSpan.lean) and [Sources](../Lean/SingleControl/Sources.lean) combine linearity, the harmonic brackets and uniqueness of derivatives on the closed region. [ChartInverse](../Lean/SingleControl/ChartInverse.lean) uses local inverses and a partition of unity to express the target divided by its weight, preserving the zero trace on the real axis. [GenerateFields](../Lean/SingleControl/GenerateFields.lean) concludes the velocity approximation without any assumption of density.
* [Conserved](../Lean/SingleControl/Conserved.lean) and [Invariant](../Lean/SingleControl/Invariant.lean) prove preservation of the fluid region for a motion staying away from its source patch. A nonzero value of the stream prevents a crossing. If an initial point were to leave the closure, the same would hold nearby, forcing the stream to vanish throughout a relative neighbourhood and the initial point to be stationary. [SignedFlows](../Lean/SingleControl/SignedFlows.lean) then uses the comparison confined to the closed region. Finally uniform continuity controls finite compositions.

## Uniform convergence on compact sets of vorticities

[WordArea](../Lean/SingleControl/WordArea.lean) shows that accepted interior points stay inside and that the global map preserves area. [CutWord](../Lean/SingleControl/CutWord.lean) gives strong convergence for a fixed cut. [Outward](../Lean/SingleControl/Outward.lean) shows that the surviving closed set misses the closure of a patch on which the cutting velocity is strictly outward, using the one-sided derivative of a defining function.

The theorem [ideal_update](../Lean/SingleControl/IdealUpdate.lean) combines the signed harmonic word and the final cut. For every compact family of vorticities and every target composition of Hamiltonian motions, it approximates the pullback in the $L^2$ norm, using a common word and an arbitrarily short positive cut. Its outward condition is local to the selected patch. It does not assert a clearance bound at the endpoints of the full inlet.

## Use in the boundary theorem

The geometric statement concerns the ideal signed motions. It does not construct the single-signal solution of the viscous equation. [The signed packet construction](Signed.md) and [the physical steering proof](JointWall.md) supply the motions in the boundary problem. The terminal cut estimates above concern the ideal operators.
