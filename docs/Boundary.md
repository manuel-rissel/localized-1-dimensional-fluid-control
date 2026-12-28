# The single boundary profile

## The inlet moment and the reflection criterion

[Theorem 2.2](../Lean/SingleControl/Theorems/Reflection.lean) applies the four-way equivalence of Theorem 7.1. The sign of a diagonal moment excludes reflection. Packet separation, rigidity and steering then yield the terminal family. A local submersion argument chooses a single coefficient for each target and set of observations. The [physical formulation](../Lean/SingleControl/Theorems/Cylinder.lean) includes pressure and the [two arc integrals](../Lean/SingleControl/Theorems/ArcVolume.lean) use the same coefficient.

## Direct proof for a positive inlet trace

[Theorem 2.2](../Lean/SingleControl/WallControl.lean) proves `Wall.BoundaryStatement`. The expanded theorem `Wall.one_boundary_profile` states the bound using the supremum over the entire time interval. [Wall.lean](../Lean/SingleControl/Wall.lean) states the physical problem. In arclength coordinates the same scalar signal multiplies $g-f$ in the normal trace and $f$ in the vorticity trace. The target lives in the divergence-free $H^1$ space with homogeneous normal trace. Controls are smooth, compactly supported in the requested time interval, have integral zero and satisfy a strict primitive bound.

## Checked steps

* [Moment](../Lean/SingleControl/Moment.lean) proves the identity $\int_I (s-L/2) f'(s) f(s)\,ds=-\frac12\int_I f^2$ and its strict sign. It gives the overlap condition without a hypothesis on the number or location of maxima.
* [Evolution](../Lean/SingleControl/Evolution.lean) gives physical solutions and continuous terminal states for families of prescribed signals. The auxiliary solver has two channels. Its first input is zero, and the factor $2/3$ on the other input cancels the normalization $3/2$ in both Green formulas. The two-input separation test fails for proportional normal profiles, as proved in `proportional_not_saturating`.
* [Pulses](Pulses.md) covers the half-line cell, including existence and all parameter derivatives, and the construction of admissible signals. [The cone theorem](Cone.md) identifies all spatial pulse directions, with both inclusions proved.
* [Regular heights](../Lean/SingleControl/Packets.lean) and [inverse branches](../Lean/SingleControl/Band.lean) give all inverse branches on one open band, including for a density with several peaks. [Rigidity](../Lean/SingleControl/Rigidity.lean) proves equality of slopes for tied positive probes and the equal-orientation contradiction **given** the continued stream identity and positive probes.
* [Endpoint](../Lean/SingleControl/Endpoint.lean) derives exact finite-dimensional observations from uniform approximation of families of test velocities. `Admissible.uniform` turns the pointwise primitive bound into a common strict bound in time.

## How equal signs are used

[Selection](../Lean/SingleControl/Selection.lean) treats one pair of branches at a time. A test separates the pair throughout a smaller interval, or every test agrees there. This finite selection replaces minimization over class sizes. [Translations](../Lean/SingleControl/Translations.lean) and [Branch](../Lean/SingleControl/Branch.lean) obtain a fixed arclength translation for any persistent tie.

[Collar](../Lean/SingleControl/Collar.lean) and [Curvature](../Lean/SingleControl/Curvature.lean) differentiate the bracket and recover equal curvature from matching responses. [Frenet](../Lean/SingleControl/Frenet.lean) and [Arclength](../Lean/SingleControl/Arclength.lean) construct the corresponding Euclidean motion in the inlet chart. [Green](../Lean/SingleControl/Green.lean) extends a smooth harmonic difference with zero Cauchy data through a crossing patch. Distributional uniqueness then continues the equality across the overlap component.

[LocalTests](../Lean/SingleControl/LocalTests.lean) gives the rigidity criterion. [Separate](../Lean/SingleControl/Separate.lean) proves the positive-trace spatial result. The fields are harmonic extensions of smooth level tests. The collar computation, Hopf argument and crossing-patch proof produce the traces and the commutator sign. [SeparateRigidity](../Lean/SingleControl/SeparateRigidity.lean) selects a finite list distinguishing all branches on a subband. It retains regularity of the branches throughout.

[SeparatePackets](../Lean/SingleControl/SeparatePackets.lean) proves the permission to use these probes conditional on the signed traces of the classes defined by the weight and the normal field. It uses a set of traces containing zero and closed under addition. The spatial result alone does not provide the physical realization of these traces or of their brackets.

The [steering notes](Steering.md) describe the injection estimates. The [spatial averaging lemma](Hamiltonian.md) and the [timed reset estimate](ResetEvolution.md) are available for compositions of Hamiltonian flows.

## From copied traces to a physical control

[SignedSaturation](../Lean/SingleControl/SignedSaturation.lean) proves `Signed.boundary_of_copies`. It reduces the control problem to realizing a smooth inlet trace on the branches that agree in weight and probe data. The [separation proof](../Lean/SingleControl/SeparateRigidity.lean) and [signed motions](Signed.md) then yield local traces. [SignedBoundary](../Lean/SingleControl/SignedBoundary.lean) passes from these traces to the boundary statement.

1. [Equal-weight motion and cuts](WavePacket.md) select branches in scaled coordinates. [The collar estimates](Collar.md) transfer the selection to the physical domain. [SignedGridPhysical](../Lean/SingleControl/SignedGridPhysical.lean) chooses the common geometry for the time mesh.
2. [ClockAttempts](../Lean/SingleControl/ClockAttempts.lean) constructs the actual finite experiments. [Their realization](Mesh.md) retains the physical force on the original clock. A smooth correction restores the integral and keeps the primitive error small. The measured jumps have uniform bounds as the mesh is refined.
3. [CalibrationRoundExists](../Lean/SingleControl/CalibrationRoundExists.lean) passes to the limit in the mesh at fixed angle. [CalibrationTwoLimits](../Lean/SingleControl/CalibrationTwoLimits.lean) then sends the angle to zero. [CalibrationOnGrid](../Lean/SingleControl/CalibrationOnGrid.lean) applies both limits to the chosen copied trace on compact parameter sets.
4. [CalibrationBoundary](../Lean/SingleControl/CalibrationBoundary.lean) supplies the physical clock to that argument. [JointWall](JointWall.md) explains steering, the terminal time window and viscosity rescaling. [Endpoint](../Lean/SingleControl/Endpoint.lean) gives exact observations for the same velocity used in the approximation.

This proof of Theorem 2.2 uses positivity of the vorticity profile on the inlet. For a signed trace, [joint packets](../Lean/SingleControl/JointSeparation.lean) and [finite lists](../Lean/SingleControl/JointExtension.lean) supply the availability used by the [reflection criterion](../Lean/SingleControl/FoldRigidity.lean).

## Standalone transport statements

[Theorem 8.1](../Lean/SingleControl/ClearanceTheorem.lean) allows every smooth inlet profile, including zero. Its cut can move the fluid even when the preceding harmonic velocities vanish. [Local saturation](../Lean/SingleControl/LocalTracesNonzero.lean) supplies the nonvanishing needed for the Hamiltonian, mixing and injection results in Sections 11 and 12.

For these compact families of prior controls, [Prior](../Lean/SingleControl/TransportBridgePrior.lean) uses the test-function convention of Section 7. All signals are supported on one compact subset of the open time interval, their derivatives vary continuously with the parameter, and all signals vanish on the specified final interval. Convergence of smooth zero extensions alone would allow the supports to approach the initial time.
