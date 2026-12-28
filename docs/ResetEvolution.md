# Section 12. Removing incoming vorticity

Import [SingleControl.ResetEvolutionTimed](../Lean/SingleControl/ResetEvolutionTimed.lean). Names here are in `SingleControl.Reset`.

[exact_averages](../Lean/SingleControl/ResetEvolutionAverage.lean) proves the **ideal averaging part** of the reset lemma. Fix a positive viscosity, total time $b$, a free delay $0 \lt a \lt b$, and any compact set of pairs of solenoidal energy data and square-integrable body forces. For every tolerance, all sufficiently large $n$ work simultaneously for all pairs. Each experiment exists and every experiment ends with vorticity of $L^2$ norm below the tolerance. [uniform_reset](../Lean/SingleControl/ResetEvolutionTerminal.lean) needs only boundedness of the incoming velocities and compactness of the forces.

The construction uses exact spatial averages between free evolutions. Obtaining the same terminal estimate by a single smooth wall signal with the prescribed primitive bound requires a separate realization argument.

## The experiment

* [ResetEvolutionDelay](../Lean/SingleControl/ResetEvolutionDelay.lean) uses the kinetic work identity on the free delay. Integration of the enstrophy estimate over restart times bounds the curl at the end of the delay, including for an initial velocity with no $L^2$ curl.
* [Mesh](../Lean/SingleControl/ResetEvolutionMesh.lean) is a string of free Navier–Stokes evolutions with the original body force translated to the appropriate start time. An [Experiment](../Lean/SingleControl/ResetEvolutionTerminal.lean) runs for $n$ intervals of width $(b-a)/n$ after the delay. Vorticity at a division point is its incoming trace. The next initial value is its orthogonal projection onto constants. [average_kernel](../Lean/SingleControl/ResetEvolutionAverage.lean) identifies this projection almost everywhere with integration against the kernel $1/|\Omega|$. There is no initial or terminal projection.
* [Mesh.energy and Mesh.tail](../Lean/SingleControl/ResetEvolutionEnergy.lean) use contraction at each projection. The latter estimate starts at any positive time, even inside a step, and charges only the body force after that time.

## Estimates uniform in the mesh

[mesh_estimates](../Lean/SingleControl/ResetEvolutionFlux.lean) gives one constant bounding both the enstrophy plus integrated dissipation and the time integral of the squared negative Sobolev norm of the derivative. The constant may depend on the domain, viscosity, horizon, and a common bound on the initial enstrophy plus the squared force norm divided by viscosity. The derivative is taken on the open intervals. The proof identifies the Dirichlet Poisson gradient of the vorticity increment with the negative orthogonal projection of the integrated flux onto the gradient space. Lebesgue differentiation gives the derivative almost everywhere. No derivative of a jump enters the estimate.

[ResetEvolution](../Lean/SingleControl/ResetEvolution.lean) also bounds increments directly by Cauchy–Schwarz applied to the weak flux equation. [Mesh.deviation](../Lean/SingleControl/ResetEvolutionUniform.lean) bounds the squared negative norm of the deviation from the last constant by a common multiple of the step size. The first step uses a uniform bound relative to zero. [Mesh.compare](../Lean/SingleControl/ResetEvolutionJoin.lean) supplies the hypotheses of the [integrated interpolation estimate](../Lean/SingleControl/ResetTime.lean).

[ideal_threshold and ideal_mesh](../Lean/SingleControl/ResetEvolutionThreshold.lean) use [the final-interval estimate](../Lean/SingleControl/ResetMesh.lean) to pass to terminal vorticity. [ResetEvolutionCompact](../Lean/SingleControl/ResetEvolutionCompact.lean) applies [compact_tail](../Lean/SingleControl/ForceTail.lean) to choose the length of this interval before choosing the mesh and the individual force.

## Perturbations in velocity and the choice of spatial motions

[strong_endpoint](../Lean/SingleControl/ResetEvolutionStability.lean) gives a bound for the squared $L^2$ difference of the terminal curls by a constant times the sum of the squared differences of incoming energy velocities and space-time forces. The constant depends on a fixed reference solution and the positive duration. This extends the common-force estimate by allowing both inputs to vary. The proof bounds the nonlinear term on the second half of the interval and integrates the comparison over the restart time. [ResetEvolutionContinuity](../Lean/SingleControl/ResetEvolutionContinuity.lean) deduces continuity on the full data space for each prescribed free interval.

[Run](../Lean/SingleControl/ResetEvolutionRun.lean) allows small errors in **velocity** at each interior update. At each step the reference velocity is reconstructed from the spatial average of the vorticity actually reached in that run. The first slot, numbered zero, just continues the free delay. The initial and final times and the force stay fixed. For each fixed number of steps the terminal curl depends continuously on the data and errors. Zero errors give an exact experiment.

[robust_averages](../Lean/SingleControl/ResetEvolutionRobust.lean) selects one positive error tolerance for all steps and all inputs in the compact set, after the mesh is fixed. The proof applies the tube lemma at zero error. The companion result `compact_incident` proves compactness of the vorticities before the next update for continuous error families.

[scheduled_reset](../Lean/SingleControl/ResetEvolutionSchedule.lean) chooses common spatial updates in chronological order. Its hypothesis `Approximates` asks that the permitted continuous maps from vorticity to velocity approximate the constant kernel in energy on any one compact family. The induction applies this to the family produced by the preceding updates. Each chosen map is independent of the individual datum.

[motion_reset](../Lean/SingleControl/ResetEvolutionMotion.lean) specializes this result to [Grid.reset_motion](../Lean/SingleControl/AverageMotion.lean). It assumes a set of admissible spatial maps containing the identity, closed under composition and satisfying [Grid.Tiling](../Lean/SingleControl/GridLimit.lean) at every positive scale. Those tilings include refinements with the required moves. The resulting updates use the transfer operator of a measure-preserving map. For maps with a measure-preserving inverse this is composition with the inverse, as shown by [Grid.inverse_action](../Lean/SingleControl/GridVelocity.lean).

## Positive operation times

[timed_motion_reset](../Lean/SingleControl/ResetEvolutionTimed.lean) includes positive time spent on spatial operations. Under the same spatial hypotheses as `motion_reset`, for each sufficiently fine fixed mesh it gives a common sequence of prescribed maps and a common tolerance $0 \lt \eta<(b-a)/n$. Each operation can take any duration $s$ in $[0,\eta)$ and leave any solenoidal velocity within $\eta$ of its prescribed output on the actual incident vorticity. The next free evolution lasts $(b-a)/n-s$, with its body force on the original physical clock. The conclusion holds simultaneously for all such runs. Slot zero may use zero duration and zero error so that the initial free delay continues undisturbed.

[late_strong](../Lean/SingleControl/ResetEvolutionTiming.lean) compares the perturbed velocity to the reference at time $s$ and restarts both trajectories at the midpoint. [safe_uniform](../Lean/SingleControl/ResetEvolutionSafe.lean) uses continuity of the reference at zero and compactness to choose an error tolerance uniformly over the given family. [Schedule.timed](../Lean/SingleControl/ResetEvolutionTimed.lean) chooses the tolerances backwards through the fixed list.

The theorem specifies sufficient bounds on operation times and outputs. [JointWall](JointWall.md) describes how physical boundary signals produce those outputs while meeting the constraints in [Wall.Admissible](../Lean/SingleControl/Wall.lean).
