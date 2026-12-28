# How the Lean formalization relates to the manuscript

The eight entries below explain how Lean represents the mathematical objects and proves the results in [*Localised one-dimensional interior or boundary controls for the incompressible Navier–Stokes system*](../manuscript/One_Profile_Control.pdf). No correction to a mathematical statement in the paper is recorded here.

For example, the paper works with real velocity fields on the torus. To use Fourier analysis, the [Lean definitions](../Lean/ControlData.lean#L595) place each velocity component in a complex function space and require its imaginary part to vanish almost everywhere.

The [result index](Manuscript.md) and [supporting guide](Supporting.md) follow the paper’s numbering. The [definition guide](../DESIGN.md) links the mathematical definitions to the Lean code.

## Definitions and proof choices

| Source location | What changes in the formalization |
|---|---|
| 1. Opening theorem and Sections 1–2 | **Order of choices.** The main statement constructs a disk field and admissible arc data, and works for every admissible pair of densities. It also carries through the final control window, linear readings, uniqueness, pressure and displacement bounds stated or developed later. A specified closed disk already suffices for the interior formula. Openness is used to find a disk. |
| 2. Remarks 1.1–1.2 and Proposition 3.3 | **Observations.** Local maps have ambient values with regularity imposed on a neighbourhood. Only values there matter. Range reduction handles dependent linear readings. Each individual mean velocity is linear. For measured subregions use positive area for the physical average. The formula extends to null regions by zero. The abstract matching result has an approximation hypothesis. |
| 3. Section 2 and Lemma 3.1 | **Fields and traces.** The bounded domain uses a local defining function, velocities with two weak partial derivatives and Green identities for traces. Smooth arclength data extend to the real line. The standalone curl comparison concerns tangent velocities. Further normal-data and periodic reconstruction statements appear in the library. Time slicing preserves the cylinder force norm. |
| 4. Theorem 2.3 and Corollary 6.4 | **Periodic coordinates.** Real fields sit inside a complex Fourier space. Normalized Haar integrals give averages and the norm includes the physical area factor. Pressure uses rescaled tests with the physical divergence. Uniqueness in the comparison is in the energy class, and for pressure it holds almost everywhere for each test. The Fourier comparison isolates (i) and (iii). The full chain includes local saturation. A proper frequency subgroup preserves a translation symmetry. For modes of just one length the projected nonlinear term vanishes. |
| 5. Sections 4–6 | **Interior approximation.** Order-one Euler returns, closed interaction spaces and continuity of endpoint families implement the construction. The argument for differences of translates is an implication from the interaction rule. A second topology can be treated by taking an inverse image. |
| 6. Sections 7–10 | **Boundary inputs.** The normal control uses a harmonic lift. With independent input data the comparison uses the integrated variational equation. The approximant has the physical curl and normal traces. No extra strong-trace theorem for arbitrary independent inputs is part of this comparison. For the standard trace a positive-trace proof is also available. The general reflection proof treats signed data. The rigidity argument uses cancellation of logarithmic singularities. |
| 7. Sections 11–12 | **Transport and local rank.** Separate the construction of a family of controls from the argument that such a family implies variation of the endpoint. The latter takes steering as a premise. Several auxiliary estimates use simultaneous steering or reversed evolutions to derive the stated consequence. |
| 8. Appendix A | **Evolution and pulses.** The proofs use explicit coefficient spaces, time translations and convergence hypotheses. Positive-time regularity and trace topology are tracked separately. The pulse estimates include a spectral proof and a passage back to physical variables. |

The 48 entries in the result index include 30 marked proved, 14 with an alternative proof, two implications, one definition and one overview. These counts describe the entries in the index. They are neither a measure of proof length nor an assertion that every informal inference was checked.

## How the manuscript is formalized

Start with [the main theorem](../Lean/SingleControl/Theorems/Headline.lean) and the [proof guide](Scope.md). The notes below also describe auxiliary proofs. The index identifies entry points in the namespace `SingleControl.Theorems` and the results used with them. The separate comparison statements are in `PlanarControl`.

- **Data and quantifiers.** [The cylinder theorem](../Lean/SingleControl/Theorems/Cylinder.lean) uses a space-time force, with equality of norms under the change to time-dependent spatial fields. A local observation map is represented by a function on the ambient space with a C¹ hypothesis on the supplied neighbourhood. It can be extended arbitrarily outside that neighbourhood. The attained endpoint has to lie inside it. The momentum equation includes a pressure distribution in time with L² spatial values. Uniqueness concerns the velocity for the same data and control.
- **Interior proofs.** [The bounded case](Interior.md) and [the periodic case](Periodic.md) use the overlap calculation and short-time propagation of support. In the bounded case the construction gives continuous families in the strong endpoint norm. This permits the final matching directly. The torus proof uses the approximation sequence of Proposition 3.3 after removing the prescribed mean. For nearby switching times it keeps the entire reference increment fixed and bounds the change of the free endpoint. [The lower bounds](Energy.md) give a stationary proof of both saturation tables. On the torus localized curls give a quotient of dimension at most two.
- **Boundary proof.** [Theorem 2.2](../Lean/SingleControl/Theorems/Reflection.lean) uses the criterion of Theorem 7.1. It applies the inlet moment, [packet calibration](Calibration.md), the rigidity argument and simultaneous steering. The rigidity proof cancels logarithmic singularities. The proof of Theorem 8.1 covers a more general list of transports than this application needs. See [the reversal guide](Reversal.md) for the shared estimates. A separate proof uses positivity of the inlet trace.
- **Analytic tools.** The formalization proves the estimates and pressure representation used in the control theorems. The paper quotes general results on the Dirichlet problem at all exponents and on curl-free distributions in H⁻¹. We have not formalized those external theorems in their full generality. The [momentum equation](../Lean/SingleControl/Theorems/Pressure.lean) is obtained through L² potentials and the product rule. The [weak Neumann argument](../Lean/SingleControl/Theorems/WeakNeumannTheorem.lean) covers the normal trace. [Delayed stability](../Lean/SingleControl/Theorems/IntegratedCurl.lean) includes the time integral of the squared curl-gradient difference.
- **Reading the proof records.** The manuscript and supporting indices record mathematical conclusions, the premises in the abstract implications and changes of argument. For example, the [sparse pulse theorem](PulseLimit.md) proves the convergence by specialized estimates. We make no claim that every intermediate calculation in the text occurs separately in Lean.

## Additional constructions and alternative proofs

| Mathematical claim | Entry point | Status |
|---|---|---|
| Disk and wall profiles chosen before the fluid data, prescribed time window and local observations | [localized_profiles](../Lean/SingleControl/Placement.lean), [main_theorem](../Lean/SingleControl/MainTheorem.lean) | Proved in the stated velocity formulations |
| Uniform wall approximation for bounded initial states and compact force and target sets | [one_boundary_profile_simultaneous](../Lean/SingleControl/WallDomain.lean) | Proved for the standard profile |
| Periodic local nonlinear observations and compact steering | [nonlinear_local_profile](../Lean/SingleControl/PeriodicDomain.lean), [profile_family](../Lean/SingleControl/PeriodicSelectors.lean) | Proved for the explicit field in the translated chart |
| Distinct disk kernels in both orders | [bounded](../Lean/SingleControl/DiskMixed.lean), [periodic](../Lean/SingleControl/DiskMixedTorus.lean) | Proved |
| Reflection criterion | [Theorems.theorem_7_1](../Lean/SingleControl/Theorems/Reflection.lean#L90) | All four assertions are equivalent under the overlap hypothesis. See the [rigidity proof](Rigidity.md) and [linear version](../Lean/SingleControl/FoldRigidity.lean) |
| Signed inlet branches and finite probe selection | [signed_selection](../Lean/SingleControl/SignedBranches.lean) | [Packet separation](../Lean/SingleControl/JointSeparation.lean) constructs the actual signed copies and proves joint availability on the reduced band |
| Exceptional parameters | [monotone_ratio](../Lean/SingleControl/InletRatio.lean), [fixed_combination](../Lean/SingleControl/InletCombination.lean) | Proved for the overlap and parity test. The [reflection theorem](../Lean/SingleControl/FoldRigidity.lean) gives the corresponding steering conclusion |
| Boundary solution class | [curl_difference](../Lean/SingleControl/MotionCurl.lean) | [Uniqueness](../Lean/SingleControl/MotionUnique.lean) follows from weak momentum, the trace identities and the energy estimate. [Pressure recovery](../Lean/SingleControl/PressurePhysical.lean) holds in rotational form |
| Generic rank of observations | [of_steering](../Lean/SingleControl/EndpointRankSteering.lean) | [Interior control](../Lean/SingleControl/EndpointRankInterior.lean) proved via analytic dependence, steering and finite-dimensional rank. [Wall control](../Lean/SingleControl/Theorems/Variation.lean#L54) follows from steering (iii). The [standard trace](../Lean/SingleControl/EndpointRankFinal.lean#L67) gives the unconditional case. |
| Forces near the terminal time | [forces_near_terminal_time](../Lean/SingleControl/ForceFloor.lean) | Both squared-norm limits and the minimax curl value proved for both control laws. The proof uses reversed unforced evolutions and compact modes |
| Physical reflection | [NoReflection](../Lean/SingleControl/MirrorWall.lean) | Equivalence between a straight-line reflection and the condition in arclength coordinates. A nonzero moment or isolated nonzero weight excludes symmetry |
| First variation at rest | [first_variation](../Lean/SingleControl/InvisibleFirst.lean) | The derivative range is the span of the observed spectral projections of the harmonic extension. Full rank gives a local choice tending to zero in the smooth topology. Includes zero trace |

The signed analysis also gives the [finite selection on a nonzero band](../Lean/SingleControl/SignedClasses.lean). [SignedRealization.height](../Lean/SingleControl/JointSeparation.lean) proves local saturation and steering under the isolated-height test. [Trace perturbations](../Lean/SingleControl/HeightTrace.lean) avoid finitely many weights. [Inlet perturbations](../Lean/SingleControl/HeightVariation.lean) preserve an entire regular fibre up to rescaling and separate one of its weights.

[The minimum distance under symmetry](../Lean/SingleControl/WallReflectionMinimum.lean) is attained by zero control. [Variation of the density](../Lean/SingleControl/MomentVariation.lean) proves that every fixed nonzero trace admits arbitrarily small normalized inlet perturbations with nonzero moment. [Viscosity scaling](../Lean/SingleControl/ListScaling.lean) transfers joint availability at viscosity one to all positive viscosities. It preserves the exact primitive at the endpoint and the compact parameter families.

[Smooth masks](../Lean/SingleControl/ListMasks.lean) have disjoint closed supports and converge against every continuous test after integration. The [finite exclusion lemma](../Lean/SingleControl/ListCutoff.lean) preserves the final integral exactly while controlling the primitive, squared integral of the change and uniform amplitude. [Joint availability](../Lean/SingleControl/JointExtension.lean) follows for every finite family of individually available smooth traces, at every positive viscosity. This proves local saturation without additional hypotheses for the standard trace. For a general signed trace it reduces the problem to proving availability on one regular interval.

[Independent adjustment](../Lean/SingleControl/InvisibleCoordinates.lean) gives infinitely many nonzero spectral projections for a nonzero boundary trace and permits assignment of any finite collection of the associated observations near zero. The [one-sign consequence](../Lean/SingleControl/InvisibleMass.lean) treats a scalar observation by a separate mean calculation.

[Symmetry](../Lean/SingleControl/InvisibleOdd.lean) forces the harmonic extension and each spectral block to be odd. [Moving the outlet](../Lean/SingleControl/InvisibleOutlet.lean) while preserving the inlet keeps the specified scalar observation invisible to first order. [Nonlinear detection](../Lean/SingleControl/InvisibleDetection.lean) follows from steering, which is equivalent to absence of reflection for signed laws satisfying the overlap condition.

The [unit disk example](../Lean/SingleControl/OutletExample.lean) compares two outlets. The same observation has zero derivative at rest for both. Moving the outlet breaks reflection symmetry and gives [generic nonlinear detection](../Lean/SingleControl/InvisibleNonlinear.lean). The [local pulse statements](../Lean/SingleControl/InvisibleLocal.lean) derive the observed variations for smooth controls.

The [finite interpolation result](../Lean/SingleControl/InteriorBridgePoints.lean) provides the two fields with matching values at every point in a finite set. [Local stress tests](../Lean/SingleControl/InteriorBridgeStress.lean) give the equivalent curl and polynomial criteria. The [terminal matching implication](../Lean/SingleControl/InteriorBridgeMatching.lean) assumes the approximation property for the supplied profiles.

[Controlled evolution on a bounded domain](../Lean/SingleControl/VariableWall.lean) allows viscosity, total force, initial vorticity and both wall data to vary together. The initial time is translated to zero. The wall parameters need joint continuity of the traces and specified derivatives in [arclength coordinates](../Lean/Planar/WallData/Control.lean). Strong convergence of the [full flux](../Lean/SingleControl/VariableTotal.lean) implies convergence of the [time derivatives](../Lean/SingleControl/VariableTime.lean) in the square-integrable dual of the Dirichlet space. The [dual pairing](../Lean/SingleControl/VariableDual.lean) uses the graph closure of smooth compactly supported functions.

[Boundary tests](../Lean/SingleControl/HeightTopology.lean) include the relative smooth topology, openness and density, joint failure with finitely many linear constraints, the placement criterion and the effect of independently controlled profiles. The [bounded](../Lean/SingleControl/InteriorBridgeBounded.lean) and [periodic](../Lean/SingleControl/InteriorBridgeTorus.lean) rank tests use translated annuli. The periodic tests are stated on a flat chart.

[Periodic evolution](../Lean/SingleControl/TorusEvolution.lean) treats joint changes of viscosity and data, moving endpoints, smoothing and short-time uniformity on compact families. The argument rescales the time axis and the force together.

The [physical pressure](../Lean/SingleControl/PressurePhysical.lean) is an L²-valued distribution in time, normalized to zero spatial mean. The proof first obtains the total pressure from the rotational equation. It applies the [bounded potential operator](../Lean/SingleControl/PressurePotential.lean) to each time test and subtracts half the squared speed. The existing vorticity energy on positive time intervals makes this possible. This avoids the general inverse-gradient theorem for arbitrary curl-free spatial distributions of order minus one. The pressure identity is expressed in rotational form.

[Free evolution](../Lean/SingleControl/FreeEvolution.lean) covers both bounded-domain spaces and compact families of forces, with consistent trajectories and delayed regularity. [Comparison](../Lean/SingleControl/DriftCompare.lean) treats both drift classes. The [linear solver](../Lean/SingleControl/DriftCompareHeat.lean) uses a coercive equation on fluxes.

The [no-torque example](../Lean/SingleControl/TorqueExample.lean) uses the three specified vortices. The negative coefficient of the small vortex is the ratio of the first two moments added together to the third moment, with an overall minus sign. [Polar coordinates](../Lean/SingleControl/TorquePolar.lean) give the factor −4π. The normalized viscous direction gives both direct sums for either force rule.

[Periodic return](../Lean/SingleControl/OrbitDifference.lean) uses membership of
the self-advection of each shifted difference in the closed space. The proof
allows a nonzero self-advection and both force conventions. It freezes the
source locally along a variation and takes the limit after correcting the
residual. The initial driving term of the periodic orbit is constant.

[Local stresses](../Lean/SingleControl/TorusStress.lean) holds on any translated
periodic disk of diameter less than one period. The velocity test uses
solenoidal fields with support on the quotient. We extend the chart
reconstruction continuously from dense scalar tests, and apply the
bounded-domain result to its pullback on the disk. The polynomial condition
uses the orthogonal complement in the scalar L² space of that disk. The
stress test uses inverse curl of the curl of the tensor divergence.
[Quotient rank](../Lean/SingleControl/TorusStressRank.lean) and the
[closed span of the mixed curls](../Lean/SingleControl/TorusStressSpan.lean)
follow without a return assumption.

[Intermediate Euler phases](../Lean/SingleControl/PhaseBounded.lean) and
[the periodic version](../Lean/SingleControl/PhaseTorus.lean) treat time-dependent
driving forces. In a bounded domain we vary the time scale about an
arbitrary instant. On the torus we choose a differentiable representative
modulo the return space at each instant. Both proofs identify the terminal
images of the velocity and its time derivative.

[Wall pulse estimates](../Lean/SingleControl/AppendixWall.lean) include the
half-line cell and the scalar cone, Lipschitz dependence on the trace,
sparse realization and corrections with an arbitrary balanced normal
profile. The pulse problem is written at unit viscosity, with a free
initial interval for energy data. The separate impulse limit theorem
takes uniform estimates and moment convergence as hypotheses. It does
not by itself establish those estimates for general jump slots.

The [bounded](../Lean/SingleControl/UniformReturnRule.lean) and
[periodic](../Lean/SingleControl/UniformPeriodic.lean) reversal proofs choose a
single family of smooth commands before the physical force in the entire
prescribed ball, the viscosity, and the incoming velocity are selected. They
use estimates on the squared energy and sampled shifts. The two forcing
rules are treated separately. In the stationary case, reversing the velocity
gives the inverse propagator on the energy space.

The [wall passage estimate](../Lean/SingleControl/AppendixWallBarrierTrace.lean)
uses four exponential barriers and recovers the factor four for signed disk
averages at points where they converge. The wall data are bounded almost
everywhere. The path class supplies a smooth spatial representative for
almost every time.

The [bounded linearized Euler evolution](../Lean/SingleControl/HigherEuler.lean)
allows Bochner integrable sources at every integer vorticity order. Its
two-time energy extension has a cocycle law and the Euclidean gradient
bound. The [jump estimate](../Lean/SingleControl/JumpEnergyChain.lean) includes
both one-sided endpoint errors. The bounded interval proof pairs the
difference equation with the error and regularizes the square root.

[Boundary transport](../Lean/SingleControl/TransportBridgeAverage.lean) includes
compact families of prior controls with a common free tail. The uniform
reset is deduced by choosing the zero target in simultaneous steering.
That independent steering proof uses a separate reset argument.
The averaged target is defined by the integral kernel, and the delayed
form includes a positive interval of free evolution.

The [periodic comparison](../Lean/SingleControl/JumpEnergyPeriodic.lean) uses
the Euclidean Jacobian norm and the L¹ norm in time of the projected
residual. Smooth comparisons are encoded by a balancing force with
continuous physical L² values. The actual force can be rough. Both domain
types feed the same finite-jump estimate.

The [conservative pressure equation](../Lean/SingleControl/ConservativeMomentum.lean)
includes the nonzero divergence of the vector test. The spatial product
rule retains half the trace of the quadratic stress. The viscous term is
written as the quarter-turn of the vorticity gradient, and the pressure
is mean zero for every time test.

The [clearance proof](../Lean/SingleControl/ClearanceBridge.lean) includes
the nullity of the exceptional set and the final cutoff formula. It treats
a fixed finite list of legs with compact families of prior data.

For the [simultaneous trace theorem](../Lean/SingleControl/JointTraceDensity.lean),
wall L² is expressed in angular coordinates. The speed of the regular
parameterization is positive and continuous on a compact interval. The
affine functionals include that speed. Punctured-domain continuation
eliminates all point coefficients before the wall functional is identified.

The [balanced reversal construction](../Lean/SingleControl/ClearanceBridgeCyclesPhysical.lean)
records the intermediate pairs before the final cut, including the zero
integrals and strict primitive bounds for each reversal.

The [periodic linearized flow](../Lean/SingleControl/HigherTorus.lean)
retains the velocity mean in the scalar recovery formula. It includes
the two-time kinetic estimate with the Euclidean gradient, conservation
of the mean and the contribution of mean drift to the vorticity.
The scalar evolution allows integrable sources at every integer order.
The velocity variation formula applies to smooth inhomogeneous solutions.

**Simultaneous periodic values.** [Interpolation](../Lean/SingleControl/TorusPointsInterpolation.lean)
allows any finite set of distinct points modulo the lattice. Its velocity is
smooth, solenoidal and mean zero. Its curl is the periodization of a smooth
compactly supported test on the given patch, orthogonal to all four moments.
The proof detects the coefficients of a putative annihilator at the poles of
the periodic Green Hessian. A compact stream function away from the observation
points corrects the radial moment without changing any prescribed values.

**Pulse convergence.** [The general limit](../Lean/SingleControl/ImpulseGeneralPulse.lean)
handles several slots per cell, independent normal and vorticity signals,
partial area-preserving maps and weakly converging wall data. The input
[Raw](../Lean/SingleControl/ImpulseGeneralRaw.lean) describes actual solutions on
the slots, their integrated momentum law with jumps and the passive packets.
The theorem concerns convergence given these solutions. Construction of
arbitrary restarted solutions is a separate question. The [sequence data](../Lean/SingleControl/ImpulseGeneralSequence.lean)
use the induced strong convergence of the background dual loads and an
L²-in-time bound tending to zero for the spatial essential supremum of
the velocity differences. The limit drift is given by a bounded representative.
These are the function space versions of the smooth trace and finite-dimensional
drift assumptions used in the estimates. The solution bounds, sampling
estimates and compatibility of the limiting data on the free tail are proved.

**Tangent tests and traces.** [WeakVelocity](../Lean/SingleControl/WeakVelocity.lean)
derives the distributional equation for all tangent H¹ tests with the actual
stress integral and recovers the integrated equation from it. Uniqueness
holds at every time for the L² velocity and almost everywhere for its H¹
representative. [The normal trace criterion](../Lean/SingleControl/WeakVelocityNormal.lean)
applies to general reconstructed wall data at every time of the controlled interval.

**The disk illustration.** [Quadrupole](../Lean/SingleControl/Quadrupole.lean)
constructs the vorticity and Dirichlet stream, checks all four moments, and
proves strict outward motion on the vertical radius including the boundary
of the disk of radius 0.54. The integral representation extends smoothly
across the origin.

**Continuously varying cleared motions.** [The scalar selector result](../Lean/SingleControl/ClearanceBridgeSelector.lean)
provides one family of appended smooth controls. Its parameter can vary
independently of the initial state, body force and earlier signal. The
construction uses a finite cover of the compact parameter space and weights
the durations of nearby motions continuously. It keeps a decomposition into
balanced reversals and a final cut, the exact signed integral, both bounds
on the primitive and the physical pullback on the surviving set. The
continuity proof uses the scalar wall data and is independent of the choice
of extension outside the fluid.

**Physical inputs for the pulse limit.** [ImpulseData](../Lean/SingleControl/ImpulseDataLimit.lean)
deduces the preceding convergence conditions from the two cell identities.
The normal background and the effective drift converge separately in time
L², the wall background converges strongly in arclength L² and the incoming
arclength corrections converge weakly. The drift space is any finite-dimensional
normed real space represented by continuous fields on the closure. The proof
bounds the cell sums independently of the number of cells, passes the bound
to the limit and derives the spatial supremum estimate. The limit has the
sum of both drifts and the sum of both wall traces. See the [input definitions](../Lean/SingleControl/ImpulseDataPhysical.lean)
for the raw solution laws, the coordinate identity and the data on the free tail.

**Periodic weak equation.** [WeakTorus](../Lean/SingleControl/WeakTorus.lean)
proves the equivalence between smooth integrated momentum and the
distributional equation for every real solenoidal H¹ test, including constant
fields. Both directions use the energy class. The equation includes the
curl pairing and the continuous extension of the stress from smooth tests.
Normalized Haar measure scales all spatial terms by the same constant.

**Automatic periodic energy identity.** [PeriodicBalance](../Lean/SingleControl/PeriodicBalance.lean)
proves existence and uniqueness for the distributional velocity equation in
the energy class with L² forcing. Testing by the solution is justified by
a time chain rule, the interpolation estimate and cancellation of the stress.
The balance law follows at every time. This identifies the formulation with
the one used by the periodic control proofs.

**Transport and outflow.** [Available traces](../Lean/SingleControl/TraceTransport.lean)
give signed directions and the two brackets. The [outflow results](../Lean/SingleControl/TraceTransportTerminal.lean)
treat one and two cuts in chronological order. The terminal comparison
transports the old fluid on the surviving set and vanishes off its image.
The estimates keep the asymmetric primitive bounds and apply uniformly to
compact sets of independently varying data.

**Initial curl and trace topology.** [Pulse convergence](../Lean/SingleControl/ImpulseSmoothLimit.lean)
also takes strong convergence of the initial curls. The time L² error
in the spatial maximum of the background wall data controls the arclength
norm, so the stronger smooth norm in the manuscript suffices. The mesh
equation takes the actual body and wall loads as arguments.

[LevelCrossing](../Lean/SingleControl/LevelCrossing.lean) gives the direct
one-observation argument with a Riesz normal and a scalar intermediate value.

[AppendixEstimates](../Lean/SingleControl/AppendixEstimates.lean) includes the
pivot-space identity, compactness with jumps, planar interpolation,
reconstruction, penetration and conformal coordinates. The energy identity
uses resolvent regularization. The strip estimate uses a torsion comparison
with domain-dependent constants. The passage bound is stated at disk-average
Lebesgue values and uses Sobolev trace order.

[CirculationDelay](../Lean/SingleControl/CirculationDelay.lean) computes the
disk counterexample and proves recovery of circulation after a fixed
positive delay. [PeriodicQuantitative](../Lean/SingleControl/PeriodicQuantitative.lean)
proves quantitative stability in physical norms on bounded sets, including
the viscosity error and the delayed gain of regularity.

[Restarting the vorticity](../Lean/SingleControl/PulseRestart.lean) constructs a
nonlinear solution for every finite sequence of ordered transport times.
The proof derives the velocity test equation from the scalar flux and
retains both the left state and the value after transport. [Slot separation](../Lean/SingleControl/PulseRestartSpacing.lean)
gives one preceding gap fraction on all sufficiently fine meshes.

For periodic fields, the [product estimate](../Lean/SingleControl/PeriodicQuantitativeProduct.lean)
uses both components of the tensor. The [Galerkin inequality](../Lean/SingleControl/PeriodicQuantitativeProductSmooth.lean)
holds in physical Sobolev norms with constants independent of the cutoff.

[Charts on the torus](../Lean/SingleControl/PeriodicExtraProfile.lean) can use
any orthogonal frame, including a reflection. The choice of disk precedes
the frame. [Finite Fourier observations](../Lean/SingleControl/PeriodicExtraFourier.lean)
retain both components and allow dependent constraints. [Parallel cuts](../Lean/SingleControl/PeriodicExtraCuts.lean)
and the [two detours](../Lean/SingleControl/PeriodicExtraDetour.lean) are separate
lemmas. The first detour records the degeneracy, the second proves reachability.

[Smooth inputs on a mesh](../Lean/SingleControl/PulseRestartRealize.lean)
give both a passive packet and an active solution. The construction uses
[scalar evolution on each segment](../Lean/SingleControl/PulseSegmentBridge.lean),
[area-preserving partial maps](../Lean/SingleControl/PulsePassageBorel.lean) and
the [arclength pairing](../Lean/SingleControl/PassiveTracePhysical.lean).
The [cell estimate](../Lean/SingleControl/PulseBackgroundCells.lean) bounds
time variation on the interval before each jump. [Uniqueness for the
effective equation](../Lean/SingleControl/PulseRestartUnique.lean) identifies
the terminal value in the spatial energy space.

[Pulse convergence](../Lean/SingleControl/PulseRestartCommon.lean) supplies
a trajectory on every mesh and fixes the effective terminal velocity
before quantifying over all realizations. The convergence is strong
in the spatial energy space. [The input hypotheses](../Lean/SingleControl/PulseRestartFamily.lean)
include the displacement expansion, two cell moments, convergence of
the prescribed data and a final interval without pulses. The
[normal profile](../Lean/SingleControl/PulseNormalSequence.lean) allows zero
flux identically. In that case its scalar representative may be chosen
to be zero.

For order $m ≥ 2$ the [periodic derivative estimate](../Lean/SingleControl/PeriodicExtraSlope.lean)
is proved for the limiting trajectory. Its derivative is square integrable
in time with values in $H^{m-1}$. The estimate applies after a positive
delay or from time zero with data of order $m$. The proof passes to the
limit in the primitives of the approximating derivatives.

The [uniform bounds](../Lean/SingleControl/PulseUniformBackground.lean)
follow from the strong convergence of the forces and the bounds on the
two arclength traces. A single constant works for the whole sequence.

[The arclength version of the pulse lemma](../Lean/SingleControl/PulseArc.lean)
starts with a smooth zero-integral normal profile and [a sequence of
physical boundary signals](../Lean/SingleControl/PulseArcSeries.lean).
It derives the harmonic lift, uniform bounds and the existence of the
nonlinear trajectories. Slot length is the square of the radius. The
gap before each slot is derived on a sufficiently fine tail. The
[remaining moment assumptions](../Lean/SingleControl/PulseArcMoments.lean)
refer only to prescribed motions, the independent passive problem and
the limiting fields. [The conclusion](../Lean/SingleControl/PulseArcLimit.lean)
includes the drift $aY+Γ$ and wall trace $G+D$, with one terminal velocity
in the energy space for all realizations.

[The physical statement](../Lean/SingleControl/PulseArclength.lean)
selects the chart from the domain. It quantifies over all pulse trains
and constructs solutions before imposing the two moment tests.
The [first cell identity](../Lean/SingleControl/PulseCoordinates.lean)
uses the displacement fields themselves and the integrated normal
signals. The passage to [finite-dimensional coordinates](../Lean/SingleControl/PulseArcEndpoint.lean)
allows linearly dependent generators. Testing strong convergence in the
ambient velocity space gives the same limit.

[Forces on a space-time cylinder](../Lean/SingleControl/ForceFubini.lean)
and iterated square-integrable forces are linked by a linear isometric
equivalence. Both conversions preserve almost-everywhere values and
the norm. The result applies to the bounded-domain proofs.

[Corollary 5.2](../Lean/SingleControl/DiskBothOrders.lean) applies to both velocity
topologies. Pullback along the velocity inclusion preserves membership
of the smooth fields and their interactions in the specified subspace.

[Theorem 8.1](../Lean/SingleControl/ClearanceTheorem.lean) includes the
identically zero inlet vorticity profile. The harmonic fields then vanish
on the closed domain, by [Dirichlet and flow uniqueness](../Lean/SingleControl/ClearanceZeroFlow.lean).
The negative normal control still moves the fluid. Its actual vorticity
trace is zero and the [terminal cut](../Lean/SingleControl/ClearanceZeroCut.lean)
works for the compact family. The [endpoint conversion](../Lean/SingleControl/TransportZeroPhysical.lean)
retains the given force and prior signals.

In Sections 11 and 12, [local saturation](../Lean/SingleControl/LocalTracesNonzero.lean)
itself implies nonvanishing. With a zero profile and zero data, the
[zero tangential solution](../Lean/SingleControl/LocalTracesNonzeroCore.lean)
would contradict injection of a nonzero target. The standalone statements
therefore require no additional overlap condition.

[Theorem A.7 in arclength coordinates](../Lean/SingleControl/AppendixWallArclength.lean)
accepts the periodic boundary data themselves. A single spatial extension
recovers the prescribed value at every point of the frame and vanishes
identically on each zero time slice. This preserves the common time support.
The normal coefficient and vorticity trace can vary independently.

## Proof choices and scope

The [proof guide](Scope.md) distinguishes the arguments used in the four main theorems from other proofs in the library. For instance, the [proof of Theorem 2.2](../Lean/Solution.lean#L144) applies the [inlet moment test and the reflection criterion of Theorem 7.1](../Lean/SingleControl/Theorems/Reflection.lean#L115). The library also contains a [direct argument for the standard inlet profile](Boundary.md).

### Hypotheses of supporting results

In each example below, the manuscript states a condition and then proves what follows from it. Lean keeps the same condition. Any application must justify that condition. The four main controllability theorems require no additional hypotheses from these examples.

- **Proposition 3.3.** Suppose that at a sequence of times approaching the final time from below, controls can approximate the velocities reconstructed from each compact family of test vorticities in a finite-dimensional space. The controls must depend continuously on the chosen test vorticity. The proposition derives [uniform approximation of compact target families](../Lean/SingleControl/Theorems/SequenceBounded.lean#L103) and [exact observation matching for an individual target](../Lean/SingleControl/Theorems/SequenceBounded.lean#L151).
- **Corollary 5.2.** Suppose a closed space of velocity fields satisfies the interaction rule in the paper and contains the specified differences of translates of a steady field. The [corollary](../Lean/SingleControl/DiskBothOrders.lean#L25) shows that the space then contains the interaction of any two admissible fields supported in the smaller disk specified in the statement.
- **Corollary 12.4, boundary case.** Start with a boundary profile satisfying the controllability property in [Theorem 7.1(iii)](../Lean/SingleControl/Theorems/Reflection.lean#L90). The [corollary](../Lean/SingleControl/Theorems/Variation.lean#L54) shows that, for an open dense set of controls, varying the control can change the prescribed independent linear measurements in every direction to first order.

### Estimates and verification records

The [pulse guide](PulseLimit.md) distinguishes input data from solution existence and the two limiting moment assumptions. The comparisons here concern mathematical statements, independent of illustrative plots or numerical diagram annotations. See the [manuscript](../manuscript/One_Profile_Control.pdf) for the figures and their captions.

After the build, run `python3 scripts/dependencies.py` for the complete local module and declaration graphs. In `.lake/build/verification/`, `modules.jsonl.gz` lists imports and source digests. The separate type and body references in `declarations.jsonl.gz` include external library names as leaves. The expression hashes help compare builds of the pinned compiler. They are not certificates. The order check retains all exported edges and ignores only compiler-generated self-references of non-theorem implementations ending in `._unsafe_rec`. The axiom check is separate.

## Workflow credit

The development used lean-workflow, lean-orchestrator, lean-elaboration-test, lean-elaboration and lean-public-release from [LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/tree/ad66167fc8997111c3e227a50bdbca622ce69d20), copyright © 2026 Scott Armstrong, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The workflow was adapted to the pinned Lean toolchain. Registry preparation also used the [lean-pkg publishing and claim guidance](https://github.com/lean-pkg/lean-pkg/tree/c160a4b878288bfeaa75a2e786ca8f5febc2edae/skills) under Apache-2.0. This distribution contains the project sources and its own verification tools. The repository includes the compiled paper. The workflow skills and editable TeX source are excluded.
