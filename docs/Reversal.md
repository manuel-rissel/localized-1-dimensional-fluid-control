# The reversal calculation in Section 8

## Clearance and reversal

[Theorem 8.1](../Lean/SingleControl/Theorems/Reversal.lean) fixes the lift from the geometry and flux. The [common passage calculation](../Lean/SingleControl/Theorems/CycleTheorem.lean) coordinates the two passages in each cycle. The [signed version](../Lean/SingleControl/Theorems/ZeroTrace.lean) handles vanishing traces and counts the absolute duration of the legs. The [preceding family](../Lean/SingleControl/Theorems/PriorData.lean) can have individual compact supports and a common final free interval.

## Passage estimates

These results distinguish prescribed comparison paths from the motion of the viscous fluid. Names below are in `SingleControl.Reversal` unless otherwise specified.

## Comparison paths

* [NormalMoment](../Lean/SingleControl/NormalMoment.lean) proves `entry` for positive inlet speed. It integrates the profile against depth up to the advancing front. The profile vanishes beyond the front by `Transition.profile_left`. We use a normalized smooth bump on (0,1). The change of variables uses its primitive and requires no derivative of the inverse at the endpoints.
* [CubicGain](../Lean/SingleControl/CubicGain.lean) proves strict positivity of the accumulated coefficient. [ComparisonCycle](../Lean/SingleControl/ComparisonCycle.lean) differentiates the two comparison maps and proves `cycle` by the group law. The full forward and reverse pair is exactly a flow of the second field for the gain times the cube of the width.
* [PushError](../Lean/SingleControl/PushError.lean) bounds the error in replacing the pushed field in the comparison velocity by its unpushed value. The bound is uniform over a fixed compact region and is fourth order in the width.
* [CycleMesh](../Lean/SingleControl/CycleMesh.lean) proves `repeated`, `summed` and `fourth_zero`. For target time `t > 0` the width is the cube root of `t / (gain * n)`. Take `t = 1/M` for the paper's mesh. [CycleTube](../Lean/SingleControl/CycleTube.lean) proves that if the comparison trajectory stays at least δ from a forbidden set, both half cycles stay more than δ/2 away for sufficiently fine meshes. These estimates concern fixed smooth flows and run in the forward direction.

## Inverse curl near a thin source

[`away_velocity`](../Lean/SingleControl/AwayVelocity.lean) applies to any nonempty subset of the wall. For a bounded source of size B with tail bounded by ε outside distance q of that subset, the inverse curl at distance at least δ is bounded almost everywhere by `C (B q² + ε)` when `0 < q < δ/8` and `ε > 0`. The constant is independent of the source and its width.

The proof uses `Boundary.TorsionBarrier`, `LayerPotential`, `LayerGradient`, `LayerApprox` and `ThinVelocity`. Keeping the exponential barrier bounded gives quadratic decay of the potential. Comparison with a cutoff plus the torsion function recovers linear vanishing at the rest of the wall. The interior ball estimate then gives the derivative bound even for observations arbitrarily close to that wall. Smooth approximation preserves the tail bound outside twice the source width.

## Identification of the field

[`harmonic_limit`](../Lean/SingleControl/FrontLimit.lean) gives the leading velocity of the injected component for fixed smooth geometry and trace. It applies to a viscous `WallPath` with zero initial state and trace `ψ(s) F`. Its assumptions include diffusivity at most σ⁴, a cumulative error at most R σ² in the drift relative to the prescribed normal flow, and a bound σ³ on the vorticity beyond a sufficiently wide inlet strip. The resulting error is at most ε σ² uniformly in time, almost everywhere at distance at least δ from the inlet, for sufficiently small σ. The harmonic stream g has boundary value equal to F times the square of the inward normal speed. With the library's positive Laplacian convention for curl reconstruction, the leading field is `−σ² moment(s) J∇g`.

The proof differs from the manuscript at two points.

* [FrontSpeed](../Lean/SingleControl/FrontSpeed.lean), [FrontDelay](../Lean/SingleControl/FrontDelay.lean) and [FrontStrip](../Lean/SingleControl/FrontStrip.lean) regularize the speed only on the part of the wall where the trace is small. They preserve the harmonic boundary value. [FrontTests](../Lean/SingleControl/FrontTests.lean) through [FrontPassive](../Lean/SingleControl/FrontPassive.lean) use thin trajectory neighborhoods and the variational comparison theorem to recover the injected profile. This does not require any derivative of the continuous inverse clock or a bound on the trace divided by speed.
* [LayerPrimitive](../Lean/SingleControl/LayerPrimitive.lean) computes the double primitive of the one-dimensional front and proves stability under smooth approximation. [LayerLaplacian](../Lean/SingleControl/LayerLaplacian.lean) computes a smooth stream corrector. Subtracting its harmonic extension enforces the zero Dirichlet condition. [FrontIdentification](../Lean/SingleControl/FrontIdentification.lean) then uses the quadratic inverse-curl estimate above in place of a Green kernel expansion.

## Nonlinear segments

* [FrontLeak](../Lean/SingleControl/FrontLeak.lean) and [InletTail](../Lean/SingleControl/InletTail.lean) prove exponential leakage and a polynomial consequence after multiplying by the physical amplitude. [FrontPassage](../Lean/SingleControl/FrontPassage.lean) and [PassageDrift](../Lean/SingleControl/PassageDrift.lean) first bound total displacement and then use the thin layer to improve the velocity estimate. [ForwardLimit](../Lean/SingleControl/ForwardLimit.lean) removes the separate hypotheses on the injected velocity and tail.
* [IncomingSegment](../Lean/SingleControl/IncomingSegment.lean) through [IncomingLimit](../Lean/SingleControl/IncomingLimit.lean) split the actual positive segment of the nonlinear wall solver into a bulk solution and an injected solution, both in the same drift. The bulk contribution to integrated velocity is bounded by a constant times the square root of the duration. At fixed passage length this suffices since the duration can be chosen arbitrarily short. `segment_limit` includes existence of the controlled segments. First choose the passage length, then an energy bound, and finally the duration.
* [InletCoordinates](../Lean/SingleControl/InletCoordinates.lean), [InletOrientation](../Lean/SingleControl/InletOrientation.lean) and [InletWeight](../Lean/SingleControl/InletWeight.lean) identify the physical normalization, the normal lift used in both signs, and the harmonic stream with the prescribed weighted trace. [The combined forward result](../Lean/SingleControl/ForwardMoment.lean) is `forward_moment`. Only support on the wall is needed. An ambient extension can be localized for the comparison.
* [LastCut](../Lean/SingleControl/LastCut.lean) proves the strong limit of the negative segment with zero trace on compact families. [LastCutEffective](../Lean/SingleControl/LastCutEffective.lean) identifies the endpoint in the effective equation. That equation allows the normal input and vorticity trace to be specified separately.

## Local errors through both signs

[PairedMoves](../Lean/SingleControl/PairedMoves.lean) proves `pair_moves`. The two effective controls share the same normal field. The positive passage produces the weighted harmonic field, and the return passage uses zero vorticity trace. The two clocks can have different shapes. Their total integrals cancel, which leaves exactly the cubic flow time in the comparison map by [collapse](../Lean/SingleControl/ReturnPath.lean).

The local comparison uses a different proof from the weighted energy argument in the manuscript.

* [BoundedBulk](../Lean/SingleControl/BoundedBulk.lean) separates the incoming vorticity into a bounded function and an error in $L^2$. Both evolve in the actual nonlinear drift. Contraction propagates the error with coefficient one, plus the force cost.
* [AlongWindow](../Lean/SingleControl/AlongWindow.lean) and [GuidedTransport](../Lean/SingleControl/GuidedTransport.lean) propagate the local pointwise estimate for the bounded part. [NearArc](../Lean/SingleControl/NearArc.lean) absorbs the coarse estimate near the inlet into a Lipschitz bound using positive clearance. [SweepFollows](../Lean/SingleControl/SweepFollows.lean) allows a tube of radius $\theta\sigma^3$ for any fixed $\theta>0$ and sufficiently small $\sigma$.
* [ForwardMove](../Lean/SingleControl/ForwardMove.lean) and [ReturnMove](../Lean/SingleControl/ReturnMove.lean) give the endpoint bounds. Once the mesh is chosen, the physical duration can be reduced to meet the prescribed leakage tolerance. The global bound on the injected part can grow between steps. Each duration can be chosen using the previous bound.

[GuardExists](../Lean/SingleControl/GuardExists.lean) gives uniform clearance for a moving compact observation set. [LabelChain](../Lean/SingleControl/LabelChain.lean) follows the material coordinates over all cycles. [LabelMesh](../Lean/SingleControl/LabelMesh.lean) bounds the cumulative loss of radius and the accumulated error. [LegSchedule](../Lean/SingleControl/LegSchedule.lean) chooses one list of positive durations for all bounded inputs and a compact family of forces.

[TravelBack](../Lean/SingleControl/TravelBack.lean) then compares the terminal vorticities after applying a fixed truncated transport operator. The incoming error enters with coefficient one. [InletClearance](../Lean/SingleControl/InletClearance.lean) provides a final cut clearing the entire closed inlet, including its endpoints.

## Realizing a schedule

[DataEvolution](../Lean/SingleControl/DataEvolution.lean) proves strong endpoint continuity for compact families with varying initial vorticity, force and both smooth controls. [CopiesLeg](../Lean/SingleControl/CopiesLeg.lean) works in the uniform closure of continuous endpoint maps. Including a convergent sequence and its limit in one compact family permits passage through successive nonlinear problems. [CopiesSchedule](../Lean/SingleControl/CopiesSchedule.lean) combines balanced pairs without adding their primitive bounds over the entire mesh.

[CopiesBefore](../Lean/SingleControl/CopiesBefore.lean) produces the physical comparison before a fixed truncation, conditional on the two individual leg approximations. [WeightedControl](../Lean/SingleControl/WeightedControl.lean) specifies the required consequence for harmonic motions.

[TimeMass](../Lean/SingleControl/TimeMass.lean) and [TimeJoint](../Lean/SingleControl/TimeJoint.lean) open free margins with the same exact mass. [MarginLimit](../Lean/SingleControl/MarginLimit.lean) removes the margins using uniform continuity. [CopiesPull](../Lean/SingleControl/CopiesPull.lean) applies the cone realization, and [CopiesPush](../Lean/SingleControl/CopiesPush.lean) applies availability of the specified extra trace. [WeightedRealization](../Lean/SingleControl/WeightedRealization.lean) discharges both leg conditions and proves `weighted_control`. This does not assert availability of an arbitrary extra trace.
