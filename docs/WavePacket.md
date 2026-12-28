# Motions on equal weights

[WavePacket](../Lean/SingleControl/WavePacket.lean) treats the autonomous scaled half-cylinder of Section 9.2. The angle is lifted to the real line. The slow level is fixed during each motion. For each branch its weight depends smoothly on the level. On the chosen compact subband the reference weight never vanishes, and every branch either agrees with it throughout or differs throughout. Other weights can repeat or vanish.

* `common_polynomial` constructs a single real Lie polynomial of degree at most the number of branches plus one. Its field and first derivative approximate the target on the reference class and vanish on the other branches. The Hamiltonian approximation includes every mixed derivative of order at most two for all nonnegative depths.
* `simultaneous_approx` uses the tie conditions on the open band to produce a smooth cutoff equal to one near the compact subband. The selector acts at every level. The angular approximation uses periodic primitives, and the depth approximation uses polynomial approximation after the exponential substitution.
* [`two_directions`](../Lean/SingleControl/WavePacketMotions.lean) supplies two finite repeated lists of elementary motions on one mesh, one list per direction. Each list is common to the branches, levels and starting points above the prescribed positive clearance. [`TracksPath`](../Lean/SingleControl/WavePacketRoute.lean) controls every point of every elementary leg. The proof permits different lists for the two directions.

## One or two cuts

[PacketCut](../Lean/SingleControl/PacketCut.lean) implements the selection in Section 9.3 on the lifted scaled half-cylinder. [The inverse construction](../Lean/SingleControl/PacketCutInverse.lean) proves `same_word`. The backward test uses the literal reversed list with negated times.

On a regular band with a nonzero reference weight and outward speed bounded below, [the two selection theorems](../Lean/SingleControl/PacketCutSelection.lean) distinguish the following cases.

* `Band.robust_one` uses a single cut when the reference weight is unique. Only the reference rectangle survives.
* `Band.robust_two` allows repeated weights. An initial cut eliminates the other weights. The probes and second cut retain precisely the branches agreeing in weight and all the prescribed velocity components.

The inputs fix the comparison of weights and tuples throughout the band. The proof chooses small probe coefficients and a narrower band before the small scale θ. The final depth differs from one by at most a constant times θ. The [perturbed tests](../Lean/SingleControl/PacketCutStabilityClass.lean) allow errors at the individual legs and cuts, including a perturbation of the starting position.

These are selection theorems for a scaled model. The [physical collar estimates](Collar.md) control trajectories with prescribed margins. Applying the selection to the actual inlet requires verifying those margins, the perturbation bounds and clearance at the endpoints. The [moment calculation](Calibration.md) also requires a spatial grid and a passive solution.
