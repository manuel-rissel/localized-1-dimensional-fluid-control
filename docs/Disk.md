# The two-disk criterion

Import [SingleControl.DiskExplicit](../Lean/SingleControl/DiskExplicit.lean) for all results on this page. The names below belong to `SingleControl.Disk`.

| Statement | Bounded domain | Torus |
| --- | --- | --- |
| Differences of translates, Corollary 5.2 | [wall_pairs](../Lean/SingleControl/DiskInteractions.lean) | [torus_pairs](../Lean/SingleControl/DiskTorus.lean) |
| Two-disk criterion, Theorem 5.3 | [theorem_5_3_i](../Lean/SingleControl/DiskBounded.lean) | [theorem_5_3_ii](../Lean/SingleControl/DiskTorus.lean) |
| Three nonzero weights, Remark 5.4 | [remark_5_4_i](../Lean/SingleControl/DiskBounded.lean) | [remark_5_4_ii](../Lean/SingleControl/DiskTorus.lean) |
| Explicit profile with arbitrary centre and weights | [explicit_wall](../Lean/SingleControl/DiskExplicit.lean) | [explicit_torus](../Lean/SingleControl/DiskExplicit.lean) |

[ClosedArrangement](../Lean/SingleControl/DiskMoves.lean) states the geometry and profile hypotheses. The middle vortex may touch the boundary of its closed disk of radius $b$. The seed has compact support in the **open** disk of radius $R/4$. The entire argument works with either sign of each angular velocity. [generic_coefficients](../Lean/Planar/TwoDisk/Generic.lean) proves openness, density and full measure of the admissible set of weights.

## Geometry and translation

1. The auxiliary enlargement lemma [Geometry.enlarge](../Lean/Planar/TwoDisk/ClosedSupport.lean) increases $b$ by a small amount to place the middle support in an open disk. All velocities, rotation cores and seed bounds stay fixed.
2. [DiskMoves.lean](../Lean/SingleControl/DiskMoves.lean) applies the outer rotation to both satellites and subtracts the original control. The resulting field supplies a rotating core for the second rotation. The carrier and the seed need only be available as a difference.
3. [DiskOrbit.lean](../Lean/SingleControl/DiskOrbit.lean) follows the open-orbit argument with an explicit substitute for its inverse function theorem step. For two admissible centres of difference $w$ and a unit complex number $β$ near $1$, opposite rotations yield $(1-β)w$. Adding the corresponding displacement for the conjugate phase gives a multiple of $w$. Subtracting gives a multiple of $iw$. The functions `phaseRe` and `phaseIm` prescribe these two components independently. Strict inequalities keep the centres admissible during intermediate moves. Thus two centres suffice. Connectedness gives every translation in $B(p,3ρ)$, with $ρ=R/4$.
4. [DiskInteractions.lean](../Lean/SingleControl/DiskInteractions.lean) takes a smaller support radius $r<ρ$ by compactness. For each pair of translates, it chooses a common half-plane normal and places the third copy at distance $5ρ/2$ from the disk centre. Subtracting this third copy from both fields leaves their mixed interaction unchanged. The proof then invokes the existing stream-function pairing and density argument.

## Control and scope

The generated return spaces in these results use constant Euler forcing and the $H^1$ topology, as prescribed for a family in Definition 4.1. Both versions conclude local saturation and scalar control, with a freely prescribed final time window. The torus geometry uses a unit cell. The operator `representativeField` rescales to period $2π$ before applying [Periodic.Controls](../Lean/SingleControl/Periodic.lean).

The explicit instances use $b=a/10$, $R=a/20$ and $L=2a$ in the chart. Their cutoffs and steady-field identities come from [Planar.Dependency.Setup](../Lean/Planar/Dependency/Setup.lean). The final geometric argument uses the full quarter-radius criterion. The proofs `theorem_2_1` and `theorem_2_3` in [DiskExplicit.lean](../Lean/SingleControl/DiskExplicit.lean) specialize the weights to one and directly recover the control assertions in [Interior.md](Interior.md) and [Periodic.md](Periodic.md).

The [two formulations of Corollary 5.2](../Lean/SingleControl/DiskBothOrders.lean) cover both the energy and order-one topologies. On a bounded domain take the velocity inclusion for the energy case and the identity for order one. On the torus the index is any natural number at most one. Pulling back the closed space preserves the assumed interaction rule. The [classification of the four return spaces](Energy.md) is a separate argument.
