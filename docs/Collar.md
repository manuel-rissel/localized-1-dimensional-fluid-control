# Physical motions in a regular collar

The namespace `SingleControl.CollarWave` connects the frozen Hamiltonian
construction in `WavePacket` to the physical harmonic fields of Section 9.2.
[`signed_motions`](../Lean/SingleControl/CollarMotions.lean) handles a single
smooth Hamiltonian. [`Window.family`](../Lean/SingleControl/CollarReady.lean)
supplies the two physical lists, probes, cuts and transport bounds
used in the [signed grid construction](Signed.md). The file
[`Collar.lean`](../Lean/SingleControl/Collar.lean) treats the rigidity argument.

## Correspondence with the manuscript

Here `f : Frame L` is the arclength frame, `w.q` is the inlet speed denoted
by f in the manuscript, `w.φ` is the wall trace, and h is λ. The two-sided
chart is f.point(s) − d f.n(s). The variable x = w.q(s)/h is lifted to ℝ.
The depth is D = |w.q′(s)|d/h. The region of initial points is
0 < d ≤ R/8. Its enlarged comparison region has 0 < d < R/4.
Both radii are independent of h.

* `band_exists` obtains a periodic frame, a two-sided embedded chart
  and a compact core from a smooth domain. `Band.harmonic_lift` constructs
  the physical stream function by smooth Dirichlet solvability.
* `Wall.word_scale` extends the absolute slope by a smooth strictly
  positive periodic function ρ. The extension agrees with the original
  on the chosen compact levels and on every active amplitude support.
* `Wall.packet` has amplitude S = time · φ · a(q) and decay V = |n|ρ.
  `Profile.laplace_identity` uses V²S = n²(q′)²S and the full chart
  Laplacian, including the curvature terms. `Profile.residual_estimate`
  bounds the source by M h exp(−c d/h), with zero source on the core.
  `Profile.correction` applies the Dirichlet velocity estimate to the
  normalized correction and gives a uniform O(h²) field error.
* `major_exists` adds h² times a fixed smooth majorant in level space.
  `Action` records a smooth compactly supported nonnegative multiplier,
  a harmonic stream with wall value −q²φ times that multiplier, and an
  actual area-preserving extension flow. `Wall.program` fixes these
  choices independently of the incident point. Signed durations enter
  the amplitude before the majorant is added.
* `Projection.band_wave` proves the scaled field estimate with error
  ≤ M h in the enlarged collar. `Wall.off_patch_closure` proves the
  physical field bound M h²/r on the closure, for 0 < r ≤ 1 at distance
  at least r from every active wall point. `Wall.compact_speed` gives
  O(h²) on any fixed compact subset of the fluid.
* `Suitable.before_exit` gives a Grönwall bound before any exit.
  `Suitable.clearance` rules out a first exit when the model remains
  above the clearance. `freeze` gives a common O(h) scaled error and
  O(h) physical displacement for every finite model route. It covers
  both the forward path and tracing the same word backwards in reverse
  order. The constants may depend on the fixed word.
* `uniform_transfer` follows repetitions of one list in a sequence of
  moving comparison sets. `exact_eventually` ensures the actual slope
  is used throughout the enlarged subband. `Tracks` controls each
  physical leg at every partial time against every target point of
  the corresponding clock interval, with scaled clearance at least
  one quarter of the model clearance parameter.
* `signed_motions` applies `WavePacket.two_directions` to one smooth
  periodic autonomous Hamiltonian that vanishes near the wall and
  for all depths above a fixed bound. Both
  signed targets have a common mesh. The selected equal-weight branches
  follow the target and the other branches follow the stationary path.
  Each actual program runs for positive leg times.

The order of choices is the Hamiltonian and tolerance, then the mesh and
signed lists, then a sufficiently small wavelength. These clearance estimates apply while model paths stay above the
prescribed scaled threshold. The two cuts, the endpoint regions and
the calibration of the retained moments are handled separately.

## Regular bands and the cut model

The physical bridge is in `CollarCutRun.lean` and its imports.
`Band.align` recovers the arclength shift of the prescribed inlet.
`Aligned.physical` periodizes the actual speed and smooth inlet trace,
and `Aligned.standard` takes the trace equal to the speed.
`Aligned.cover` covers every active wall point by an inverse branch.
`site B i u d` is the point at physical depth d below the inlet
arclength B.a i u, and `position B i h u d` is its lifted scaled pair.

`selected` applies `Separate.separating_band` and constructs the frame,
collar, shifted trace, inverse branches and finite probe family on one
and the same domain. `Selected.singleton` identifies the selected tuple
class. `window_exists` and `Window.data` also work with any prescribed
persistent tuple classes as in the packet lemma. They shrink around the
chosen height and obtain a common positive lower bound on the outward
scaled flux using compactness of the closed subband and finiteness of
the branches.

`branch_motions` proves the signed motion theorem on the actual finite
family of inverse branches. A uniform physical neighborhood of each
closed subpatch lies in the corresponding enlarged branch chart.
Consequently every partial path retains the original branch index.
`Window.off_patch` states the off-support field estimate using the
original arc positions of all the active branches.

`Window.realizes` uses exactly the `PacketCut.Band` level set and
weights. It turns a `PacketCut.Robust` predicate into a physical
`Walk`, verifies positive clearance and displacement for all partial
paths, and proves the terminal predicate at the actual new coordinates.
It allows the start to have moved by C h from the frozen anchor, so a
preceding translation can change the starting depth and phase. For
the inverse test it takes `PacketCut.inverse` in the model and executes
the original physical list backwards. This construction alone does
not imply the availability or joint realizability of the finite probes.

The converse test for physical survivors is in `CollarSurvivors.lean`.
`survivor_test` starts with a physical walk in the closed fluid avoiding
the inlet. A speed bound keeps every partial path on the same branch.
Near that patch, the only part of the boundary is the inlet itself.
The scaled depth is consequently positive, with no prescribed lower
bound. The proof temporarily extends the model field by clipping its
depth below −1. Grönwall comparison keeps the model above that level,
so the original model equation holds on the entire leg. This yields
`PacketCut.Jumps` with the specified error at every interface, for
both time orders.

## Short cuts, probes and backward clearance

`CollarDifferential.lean` identifies the spatial differential at the
wall with the pair of measured tangent and inward normal components.
`Projection.expansion` proves the first-order displacement formula for
an actual smooth bounded flow in the plane, including continuations
on the exterior side. Both signs of the duration are allowed. For
each desired scaled error the theorem first supplies a fixed physical
neighborhood of the wall, then takes h sufficiently small.

`cut_test` and `probe_test` in `CollarActualCut.lean` and
`CollarActualProbe.lean` quantify over every sufficiently close
starting point on the correct physical branch. The first realizes
`PacketCut.Cut` in the open fluid and excludes `PacketCut.Lost`
even for survival in the closed fluid. The second realizes
`PacketCut.Across` with every intermediate physical point in the open
fluid. The backward list consists of positive probe times and uses
the fields of `Signed.motion`. Their negatives appear on the measured
forward legs. `walk_advance` and `times_retreat` identify these lists
with the forward and backward maps used by `Signed.both_kick`.

`Window.central` in `CollarCentral.lean` applies the inverse test to
a physical point of `Cut.initial` above any compact height band.
`Window.initial_depth` derives the scaled lower bound from the
outward normal measurement. `Window.metric` converts the scaled
endpoint displacement into a physical bound independent of the
word. The backward wave and the subsequent probe list avoid the
entire closed inlet. To include all wave supports, the hypotheses
are an `InverseTest` on an enlarged compact band with cutoff depth
κ strictly smaller than r θ times the flux bound, and a
`SmallProbes` estimate there. The latter asks that every partial
backward probe displacement be at most κ/32.

## Both lists in the fluid

`Window.clear` combines the central argument with
`Signed.outside` away from a compact set containing the wave
supports. The compact set may extend beyond the smaller working band
on which selection is tested. Accordingly, the backward model margin
is required throughout the surrounding open band.
`Window.two_clear` applies this argument to the two different cuts
and includes the backward probe schedule after the second one.
`Signed.cleared_cut` supplies an outward cut with the required
clearance near the inlet ends.

On the smaller band, `Window.selected_rects` transfers both the
guaranteed survival and the guaranteed loss tests to physical
coordinates at every active wall location. `Window.selection`
applies the Taylor expansion of projected depth, obtaining the
selection inequalities for every system of labels satisfying the
phase and slope bounds. `cell_labels` proves the needed
approximation of reciprocal slopes by the grid-centre reciprocals
uniformly on compact subbands, including all branches.

`Window.execute` constructs a physical passage for the actual two
lists. It includes clearance of both inverse routes, the common
survivor set, the operator on all scalar initial data, a
`Mesh.Kick` with signed charge −(α+1)Th, the displacement and
thinness bounds, and `Calibration.Selection` on this same set.
`Window.uniform` supplies a common bound before choosing T. This
theorem takes the small positive probe budget, the two model lists
with their tests on the smaller band, and both inverse margins on the
surrounding band as inputs. The lists may depend on T and are fixed
before h tends to zero.

## Wall orientation

`centered_band` places the closed inlet strictly inside one period
of an aligned global frame. The nominal vector field V has inward
normal component equal to the inlet profile on this arc.
`Aligned.positive_flux` therefore identifies the outward flux of
the preparation drift −V with the positive inlet level at every
active point. `Aligned.windows` transfers the level bounds to
that drift when the window widths stay below their centre levels.

## Selection at the edges

`Edge.motion` in `CollarSelector.lean` applies one smooth
selector on the whole open band. On the working interval it is one.
At transition levels the target Hamiltonian is multiplied by a scalar
between zero and one. The support and localization are preserved,
and the same Lipschitz bound applies. `Edge.compile` upgrades this
forward approximation to a statement about the literal inverse of
the same list at every height. `Edge.pair` combines two such lists.

`Edge.two_cuts` retains both forward tests on the compact working
interval and proves the inverse tests throughout the open band.
This covers every transition region. `Window.family` in
`CollarReady.lean` pays for the probe times, applies both cuts,
and constructs the physical family near any interior height of a
persistent regular window. In particular the model lists and the
inverse margins required by `Window.uniform` follow from these bounds.

## Old-fluid transport

`FirstOrder.ordinary` proves the displacement expansion of a flow
leg for moving initial points. `FirstOrder.fast` uses off-patch
decay on a closed ball inside the fluid to show that one fast leg
has zero first-order displacement. The first exit argument keeps
the full trajectory on the ball. The two fixed lists, cuts and
signed probe schedule then give `drift_limit`. The signs of the
probe coefficients are reversed when passing from the backward
schedule to the forward action.

For smooth tests vanishing on the wall, `shift_bound` uses the
Lipschitz estimate between each discarded point and its nearest wall
point. Every interior point eventually survives. Dominated
convergence gives strong convergence of the divided differences in
the fluid L² space. `applied_expansion` in `CollarApplied.lean`
combines these facts for every sequence of positive mesh sizes
tending to zero. It proves `Calibration.Expansion` for the same
survivors and transport maps used above, with the wavelength gain
included in the limiting drift.

## Cells, copies and calibration

In the centred frame `branch_value` and `branch_slope` recover the
original level and signed derivative. On the persistent class
`copy_shift` identifies each branch as a fixed translation of the
primary one. The two integrals in `cell_copy` agree exactly on these
branches. This identifies both the window mass and the integral of
the copied test before forming any quotients.

The arclength cells are measurable images of half-open level
intervals. `cell_dist` uses the lower bound on the absolute slope to
bound the radius. `cell_plateau` gives a segment on which the
window is one, including for a decreasing branch. `cell_lower`
then uses the upper derivative bound for the inlet to bound the
mass below by a positive multiple of the mesh size. `cell_bounds`
in `CollarBounds.lean` combines these estimates with the preparation
mass and test bounds, uniformly over branches and admissible grids.
`cell_count` and `cell_length` also give a count bound and two-sided
length bounds. The cell and integral estimates in `cell_bounds` and `cell_copy`
enter `Signed.spatial_tiles`.

## Common limit for temporal signals

`drift_multiplier` represents the limiting drift by a bounded
linear map from scalar to vector L². Its norm is bounded by a fixed
constant times the small angle T. The constant is chosen before T.
For a sequence of calibrated physical trials `incoming_data`
extracts one subsequence and one wall error with norm bounded by a
constant times T. `Normalized.subseq` preserves their spatial limit
on every further subsequence tending to infinity.

`Normalized.prefix` in `CollarPrefix.lean` allows uniformly
converging temporal coefficients sampled at the actual stop times
in the mesh cells. It gives the weak limit up to every terminal
time. `Normalized.receiving` identifies the corresponding load in
the cut equation as the requested boundary load plus the wall
error multiplied by the same limiting temporal coefficient.

## Clocks and the fixed-angle limit

Here the time mesh is h. The spatial mesh in the preceding
estimates is λ = A₀h. In the code `gain` is A₀ and T in
`CollarWave.drift` denotes the small angle θ. The slot radius is
ρ = Rh with R = θ⁶A₀. The charges of the two cuts together are
−(α+1)θλ. The slot drift has integral −ρ times the mass of the
nonnegative preparation. [`Clock.netCost`](../Lean/SingleControl/ClockProgram.lean)
is the total positive compensation for these charges. It does not
depend on h at fixed angle.

[`Timing.level_error`](../Lean/SingleControl/CollarClockError.lean) splits
the L² error of the compensated background into the loss on the
masked slots and the refund of its integral. For n slots of radius
ρ these are bounded by a constant times √(nρ²) and a constant
times nρ² respectively. The identity nh = b − a and the choice
ρ = Rh give a uniform bound going to zero in
[`Clock.level_limit`](../Lean/SingleControl/CollarClockLimit.lean).
[`Clock.fine_clock`](../Lean/SingleControl/CollarClockData.lean)
chooses the smallness conditions simultaneously. The choices hold
over the compact parameter space and all compatible slot lists.

[`Signed.GridPlan.answer_mesh`](../Lean/SingleControl/CollarMesh.lean)
applies the measured-mesh convergence theorem to the same physical
trials. It uses the old-fluid expansion, the normalized packet limit
and the sampled temporal coefficients. It assumes the measured
solutions of the kicked equations, the effective answer and their
stated data bounds and convergence. The
[calibration argument](Calibration.md) handles the subsequent
small-angle limit.
