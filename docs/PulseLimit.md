# Pulse convergence on a bounded domain

## Scaling and estimates for moving data

The [half-line calculation](../Lean/SingleControl/Theorems/CellGeneral.lean) treats moving data. [Scaling](../Lean/SingleControl/Theorems/CellScaling.lean) and the [cone argument](../Lean/SingleControl/Theorems/CellCone.lean) relate the cell problem to the physical pulse shapes. For the free interval see the [integrated difference estimate](../Lean/SingleControl/Theorems/IntegratedCurl.lean) and the [compactness of the delayed endpoints](../Lean/SingleControl/Theorems/FreeCompact.lean).

## The physical pulse lemma

[Lemma A.6 in the manuscript index](Manuscript.md) studies a sequence of short boundary pulses and partial transports. Two different contributions survive as the mesh size goes to zero. Displacement of the old vorticity adds a drift. The first normal moment of the incoming vorticity changes the effective boundary trace.

Begin with [`PulseRestart.Arc.wall_pulses`](../Lean/SingleControl/PulseArclength.lean). The domain determines the arclength chart before the physical data are chosen. With a chart already fixed, [`physical_convergence`](../Lean/SingleControl/PulseArcConvergence.lean) is the shorter entry point. The statements use the namespace `SingleControl`.

## Data and existence

1. [`Plan`](../Lean/SingleControl/PulseArcPlan.lean) records the time cells, end times, radii, motions and two independent signals on each slot. The duration is the square of the radius. The zero waveform in the timing record places no cancellation constraint on either signal.
2. [`Series`](../Lean/SingleControl/PulseArcSeries.lean) supplies the zero-integral normal profile, forces, initial vorticities, smooth background approximations and the common final interval. Spatial estimates for the traces use arclength derivatives through order two. Variation is measured separately on each cell.
3. [The normal lift](../Lean/SingleControl/PulseNormalLift.lean) has the prescribed flux and zero curl. [Scalar recovery](../Lean/SingleControl/PulseNormalSequence.lean) uses a bounded projection for nonzero profiles. A zero profile permits the zero representative. [The drift identity](../Lean/SingleControl/PulseArcValues.lean) is valid in both cases.
4. [The tail argument](../Lean/SingleControl/PulseArcTail.lean) shows that separation of end times leaves enough room for every slot and a preceding gap once the mesh is sufficiently fine. Discarding a finite prefix preserves the terminal limit.
5. [The passive equation](../Lean/SingleControl/PassiveTraceExist.lean) starts at zero independently of the active solution. The [wall pairing](../Lean/SingleControl/PassiveTracePhysical.lean) uses the physical arclength measure. [Uniqueness](../Lean/SingleControl/PassiveTraceUnique.lean) identifies the passive packet on the closed fluid.
6. [The partial map](../Lean/SingleControl/PulsePassageBorel.lean) acts on survivors. Its induced [operator](../Lean/SingleControl/PulsePassageOperator.lean) is an L² contraction. The [adjoint](../Lean/SingleControl/PulsePassageMotion.lean) pulls tests back and vanishes off the surviving set.
7. [The finite evolution](../Lean/SingleControl/PulseRestartRealize.lean) solves the nonlinear problem up to the next transport, then restarts with the transported full vorticity. [`Realizes`](../Lean/SingleControl/PulseRestartRealize.lean) records the initial condition, physical signals, transported packet and force for the resulting path.

## Moment hypotheses and conclusion

The [physical assumptions](../Lean/SingleControl/PulseArcPhysical.lean) compare the pullback of each smooth Dirichlet test with the original test to first order. The error is uniform over the slots for that test. The drift increments lie in one fixed finite-dimensional space. The [first cell identity](../Lean/SingleControl/PulseCoordinates.lean) sums the displacements and integrated normal signals. The resulting step functions converge strongly in time and space.

The second cell identity tests the transported passive endpoints. Its sign uses the negative of the outward normal derivative. The boundary step functions converge weakly in L² of time and arclength. A concrete application of the lemma must verify both cell identities, the displacement expansion and the prescribed data limits for its chosen train.

[`PhysicalConclusion`](../Lean/SingleControl/PulseArcConvergence.lean) gives realizations before imposing the moment hypotheses. [`Terminal`](../Lean/SingleControl/PulseArcLimit.lean) fixes one effective endpoint for **every** realized sequence, with drift $aY+\Gamma$ and trace $G+D$. The [uniqueness argument](../Lean/SingleControl/PulseRestartUnique.lean) removes dependence on the multiplier or solution representative. The terminal velocities converge strongly in the velocity space $V$, named `Spatial.X` in Lean. The conclusion includes eventual membership of the actual velocities in that space.

## How this relates to the main theorem

The [boundary control proof](Boundary.md) uses a specialized construction of available traces with its own estimates. The general pulse result above can be checked independently. A dependency from one result to another is certified by a path through proof bodies in the [audit](../README.md#reproduce-the-checks).

```lean
import SingleControl
#print SingleControl.PulseRestart.Arc.Series
#print SingleControl.PulseRestart.Arc.Physical
#print SingleControl.PulseRestart.Arc.PhysicalConclusion
#print SingleControl.PulseRestart.Arc.Terminal
#check SingleControl.PulseRestart.Arc.wall_pulses
#print axioms SingleControl.PulseRestart.Arc.wall_pulses
```
