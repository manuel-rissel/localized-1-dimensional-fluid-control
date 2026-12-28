# What the three proofs establish

The [manuscript index](Manuscript.md) lists mathematical statements in order. The [supporting arguments](Supporting.md) include intermediate results and examples. This page explains how to read the statements and how to check which proofs depend on one another. Unless fully qualified, names below are in `SingleControl`.

## Both bounded-domain laws

[Localized control](../Lean/SingleControl/Theorems/Headline.lean) first provides a disk and shows that there are admissible arcs and densities. The conclusion then holds for **every** admissible pair of arcs and densities, chosen before viscosity, time, initial state, force, target or observations. [The cylinder theorem](../Lean/SingleControl/Theorems/Cylinder.lean) starts with a specified disk and a specified pair. It uses a single [Bochner representative](../Lean/SingleControl/ForceFubini.lean) of the given space-time force for both laws, preserving its norm. The two coefficients are chosen separately.

The library calls the ambient vector L² space `H Ω`. Its subspace `Solenoidal Ω` represents the paper's energy space. [Orthogonality](../Lean/SingleControl/InteriorFormula.lean) to all H¹ gradients is the weak divergence and tangency condition on the initial velocity. [`X Ω`](../Lean/Boundary/Spatial.lean) is the H¹ space of solenoidal tangent velocities. Its norm comes from the velocity and both first derivatives in a Hilbert product.

The observation map has a supplied neighbourhood $U$ of the target $v$. Only its restriction to $U$ has to be C¹. A local function can be extended arbitrarily outside its domain. The endpoint belongs to $U$, is within the specified positive tolerance of $v$ and has all the same observation values as $v$. Taking $b=0$ gives support in $(0,T)$, and $0 \lt b \lt T$ gives a prescribed shorter window. [Linear matching](../Lean/SingleControl/Theorems/RangeBounded.lean) passes through the range of the observation map so that no independence hypothesis is needed.

## Interior control on a bounded domain

[`Theorems.theorem_2_1`](../Lean/SingleControl/Theorems/Main.lean) uses the [literal radial formula](../Lean/SingleControl/InteriorFormula.lean) restricted to the domain. The support and solenoidal property occur in [`Interior.Works`](../Lean/SingleControl/Interior.lean). Only the scalar coefficient is variable. [`Theorems.interior_physical`](../Lean/SingleControl/Theorems/Cylinder.lean) returns the velocity, its initial and terminal values, the pressure equation and uniqueness against energy solutions for that load. [The pressure argument](../Lean/SingleControl/Theorems/Pressure.lean) uses the homogeneous trace identities. The [interior guide](Interior.md) and [disk construction](Disk.md) detail the underlying proof.

## Boundary control

The prescribed traces are $α(t)(g-f)$ for normal velocity and $α(t)f$ for vorticity. The [motion](../Lean/SingleControl/Wall.lean) includes both weak boundary identities. [Signed flux](../Lean/SingleControl/Theorems/ArcVolume.lean) integrates to $-α(t)$ and $α(t)$ on the two arcs. Each integrated volume vanishes at $T$ and stays within an arbitrarily small budget at intermediate times. The [pressure](../Lean/SingleControl/PressurePhysical.lean) belongs to the same trajectory. [Uniqueness](../Lean/SingleControl/MotionUnique.lean) compares velocities for the same equation and data.

The proof in [`Theorems.theorem_2_2`](../Lean/SingleControl/Theorems/Reflection.lean) uses the negative diagonal moment for the inlet, the inlet overlap and parity test, the reflection criterion and steering. For general traces the full equivalence in `Theorems.theorem_7_1` assumes overlap. Its uniform part chooses a smooth family depending on the target before varying the initial state and force. [`Theorems.Uniform.cylinder`](../Lean/SingleControl/Theorems/CylinderFamily.lean) addresses compact sets of space-time forces and all their representatives. The individual nonlinear matching result can depend on the data. [`Wall.theorem_2_2`](../Lean/SingleControl/WallControl.lean) gives a separate [proof for positive inlet data](Boundary.md).

## Periodic control

[`Theorems.theorem_2_3`](../Lean/SingleControl/Theorems/Main.lean) uses an arbitrary orthogonal chart, a disk on which the quotient map is injective, and the prescribed profile. The terminal order $r$ is any natural number, including zero. The force has order $\max(1,r)-1$. Its reality condition expresses a real force in complex Fourier coordinates. The target mean is the initial mean plus the time integral of the mean force. The solution satisfies that identity for all times. The derivative of a nonlinear observation map must be onto on the **zero-mean** directions. Continuous linear observations require no rank condition. The error is measured in the physical Sobolev norm. See the [periodic guide](Periodic.md) and [Fourier observations](../Lean/SingleControl/Theorems/RangeTorus.lean).

## Reading the proof dependencies

The paper explains mathematical prerequisites. The Lean graph records constants used by the terms that prove the results. Two theorems can use the same estimate without either theorem invoking the other. A public import alone also gives no evidence of a proof dependency.

### Which results does a proof use?

After building and running `python3 scripts/dependencies.py`, the following commands test representative paths. Each name is fully qualified. Adding `--require` makes the command fail if a requested path is missing.

```sh
python3 scripts/proof_path.py --require SingleControl.Theorems.localized_control \
  SingleControl.Theorems.main_cylinder SingleControl.Theorems.volumes
python3 scripts/proof_path.py --require SingleControl.Theorems.theorem_2_2 \
  SingleControl.Theorems.moment_controls SingleControl.Theorems.theorem_7_1 \
  SingleControl.SignedRealization.packet_separation_via_joint_rate \
  SingleControl.Calibration.list_uniform_compensated SingleControl.SignedRealization.JointClock.round \
  SingleControl.WavePacket.realize_mode SingleControl.Bracket.realize_in
python3 scripts/proof_path.py --require SingleControl.Theorems.theorem_8_1_signed \
  SingleControl.Theorems.ZeroTrace.mixed_transport SingleControl.Cut.effective_cut
python3 scripts/proof_path.py SingleControl.Theorems.theorem_2_2 \
  SingleControl.Cut.word_limit SingleControl.Theorems.theorem_8_1
```

The proof of Theorem 2.2 applies Theorem 7.1 to the inlet. It reaches calibration through packet separation and reaches bracket generation through rearrangement. The last query distinguishes the transport argument used for the selected packets from the more general statement of Theorem 8.1. Theorem 2.2 uses the transport and cut estimates directly. Theorem 8.1 has a separate proof and axiom check.

For another example, [Proposition 3.3 on the torus](../Lean/SingleControl/Theorems/SequencePeriodic.lean) removes the mean and uses [orthogonal projection](../Lean/SingleControl/Theorems/ProjectedFields.lean) on a finite span of reconstructed test velocities, even at order zero. The later free interval is chosen after the projected family and before the tolerance at the switch. The proposition assumes the specified approximation property along a sequence. The main control theorems do not take this property as input.

The [proof path tool](../scripts/proof_path.py) uses value references by default. Its `--types` flag adds references from types. The [required paths](proof-routes.txt) and [paths across libraries](library-routes.txt) are tested inside Lean as part of each audit. The [full graph](../scripts/dependencies.py) includes the remaining local constants and records external references as leaves.
