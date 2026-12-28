# Controls on a time mesh

[MeshRead](../Lean/SingleControl/MeshRead.lean) divides the effective evolution at the chosen times. The normal amplitude, wall trace and body force are restricted from the global clock. Each jump applies a prescribed bounded linear map to the incoming vorticity. [MeshGrid](../Lean/SingleControl/MeshGrid.lean) gives a unique continuous endpoint response to the data and parameters when every jump lies outside the common closed support.

[MeshPhysical](../Lean/SingleControl/MeshPhysical.lean) realizes the extra cone trace between consecutive jumps by a scalar control determined by the control parameter alone. Its integral equals that of the prescribed amplitude on that interval. The primitive error is uniformly small. The same control works for the entire compact family of initial data and forces.

[MeshKick](../Lean/SingleControl/MeshKick.lean) composes two realizable impulses. [MeshFinish](../Lean/SingleControl/MeshFinish.lean) and [MeshGap](../Lean/SingleControl/MeshGap.lean) place one at the end of a free interval. The free evolution can begin from any member of a compact family. A short final wait after the impulse restores the common clock time.

[MeshImpulse](../Lean/SingleControl/MeshImpulse.lean) realizes one interval followed by the jump. [MeshRestart](../Lean/SingleControl/MeshRestart.lean) chooses the required restart accuracy uniformly from continuity of the remaining endpoint map. [MeshList](../Lean/SingleControl/MeshList.lean) then joins the controls in order, retaining the original parameter for every interval.

[MeshRealization](../Lean/SingleControl/MeshRealization.lean) proves `Mesh.realization` for the full finite mesh. Given a realizable linear jump with integral w and primitive budget e, n repetitions have exact extra integral nw and primitive error at most ne plus an arbitrarily small tolerance. The accuracy in terminal vorticity is uniform over the prescribed compact families. The number of intervals is arbitrary and fixed. Convergence of the corresponding endpoints as the mesh is refined requires additional estimates.

## Dynamics at jumps

[MeshKinetic](../Lean/SingleControl/MeshKinetic.lean) proves `Mesh.ReadsKicked.jump_law` with the original body force and both original boundary signals. The law uses the incoming vorticity at each jump to compute the change of velocity. [MeshBefore](../Lean/SingleControl/MeshBefore.lean) retains the preceding solution, its continuous left limit and the actual right value at each jump. Thus the integrated identity and the local [two-lift solution](TwoLift.md) use the same data.

[MeshPreSlot](../Lean/SingleControl/MeshPreSlot.lean) identifies the vorticity before a jump with the strong solution driven by the corresponding two wall profiles when the initial state is reconstructed from a curl. [MeshEndpoint](../Lean/SingleControl/MeshEndpoint.lean) gives the strong left limit of the remainder. [MeshLocalTrace](../Lean/SingleControl/MeshLocalTrace.lean) isolates the relevant pulse, and [MeshTrainTrace](../Lean/SingleControl/MeshTrainTrace.lean) identifies the wall load difference on the whole time interval. These formulas allow nonzero pulse integrals.

## Rough initial data and the free final interval

[MeshStrongStart](../Lean/SingleControl/MeshStrongStart.lean) chooses a positive restart time before the first sampling gap. [MeshRoughMotion](../Lean/SingleControl/MeshRoughMotion.lean) and [MeshRoughLimit](../Lean/SingleControl/MeshRoughLimit.lean) then cover arbitrary solenoidal initial velocities. The gap must start strictly after zero.

[MeshMaterial](../Lean/SingleControl/MeshMaterial.lean) lists the required passive and geometric estimates. [MeshSampleEstimate](../Lean/SingleControl/MeshSampleEstimate.lean) derives the sampling bounds from the local lifted equations with uniform constants. [MeshSampledRead](../Lean/SingleControl/MeshSampledRead.lean) constructs the calibrated evolution once the sampling bounds hold. [MeshMatches](../Lean/SingleControl/MeshMatches.lean) identifies both endpoints and supplies the final free balance if the background is switched off there. The signed sampling and uniform estimates below supply the lifted equations. [Calibration](Calibration.md) covers the limit.

## Signed sampling estimate

[MeshRegularRead](../Lean/SingleControl/MeshRegularRead.lean) proves `Mesh.Regular.read` from the physical input bounds and prescribed passive packets. The solution may start at an arbitrary solenoidal velocity. A uniform threshold for the mesh size follows from `Mesh.fine_small`. The conclusion includes `Mesh.PriorValues` for time sampling and `Mesh.Matches` for terminal recovery.

The proof uses the variation of the masked background on the gap and pulse together. [MeshVariation](../Lean/SingleControl/MeshVariation.lean) and [MeshToll](../Lean/SingleControl/MeshToll.lean) bound the derivative term in the integrated energy inequality. [MeshEnergyMotion](../Lean/SingleControl/MeshEnergyMotion.lean), [MeshEnergyGraph](../Lean/SingleControl/MeshEnergyGraph.lean) and [MeshEnergyFlux](../Lean/SingleControl/MeshEnergyFlux.lean) identify the actual advected vorticity, homogeneous boundary data and passive flux on that interval. [MeshEnergySlice](../Lean/SingleControl/MeshEnergySlice.lean) constructs the lifted equation. [MeshRegularSlice](../Lean/SingleControl/MeshRegularSlice.lean) applies it to every jump. The costs are uniform under the bounds in [MeshRegular](../Lean/SingleControl/MeshRegular.lean). The pulse can have nonzero integral.

The input construction and the limit of the calibrated grids remain separate from this sampling proof.

## The physical clock

[ClockTiming](../Lean/SingleControl/ClockTiming.lean) and [ClockSchedule](../Lean/SingleControl/ClockSchedule.lean) place the jumps at cell centers. The slot record carries only timing information. The signed pulse itself enters the physical equation separately. [ClockRange](../Lean/SingleControl/ClockRange.lean) proves that the masked control leaves a neighborhood of each center free. [ClockAdjusted](../Lean/SingleControl/ClockAdjusted.lean) gives an exact integral correction before the first cell without changing the variation on the sampling intervals. [ClockLoss](../Lean/SingleControl/ClockLoss.lean) bounds the loss of the primitive and the squared time error by the total length of the modified regions times the corresponding amplitude bound.

## Physical realization of a compensated train

[ClockSignals](../Lean/SingleControl/ClockSignals.lean) splits the two trace directions into the single prescribed control and a nonnegative correction on the inlet. The correction vanishes on the free time windows. [ClockCancellation](../Lean/SingleControl/ClockCancellation.lean) proves exact cancellation at the terminal time. [ClockBound](../Lean/SingleControl/ClockBound.lean) controls the error at intermediate times.

[ClockTrial](../Lean/SingleControl/ClockTrial.lean) applies the finite mesh realization to these inputs and gives a trial with its actual kicked readings. It requires a kick, admissible trace directions, a timed mesh and a smallness bound. The [calibration proof](Calibration.md) relates these readings to the prescribed terminal map.

## Uniform control as the mesh shrinks

[ClockEstimates](../Lean/SingleControl/ClockEstimates.lean) fixes common energy and variation bounds before choosing the mesh. [ClockMeasured](../Lean/SingleControl/ClockMeasured.lean) applies the signed sampling theorem to each physical trajectory. [CollarClockLimit](../Lean/SingleControl/CollarClockLimit.lean) gives the uniform time norm error. [ClockAttempts](../Lean/SingleControl/ClockAttempts.lean) puts these results together for each fixed angle and for every sufficiently fine mesh. In particular the terminal readings in the convergence argument are those approximated by the physical controls. The estimates are uniform on the compact parameter sets for the initial data, the body force and the time controls.
