# Periodic control by a single profile

## The proof of Theorem 2.3

[Theorem 2.3](../Lean/SingleControl/Theorems/PrimalTorusTheorem.lean) allows any orthogonal frame. A [reflected chart](../Lean/SingleControl/Theorems/PrimalTorusFrame.lean) changes the sign of the seed. [Local quadratic interactions](../Lean/SingleControl/Theorems/PrimalTorusLens.lean) and the support argument give the required density. [Uniform increments](../Lean/SingleControl/Theorems/PrimalTorusHypothesis.lean) supply the hypothesis in [the sequence argument](../Lean/SingleControl/Theorems/PrimalTorusMatching.lean). The mean follows its forced evolution throughout. The matching step tests the derivative only in zero-mean directions.

## Fourier conventions and an alternative proof

Names below belong to `SingleControl.Periodic`. The source is [Periodic.lean](../Lean/SingleControl/Periodic.lean).

* `theorem_2_3` works for every centre and positive scale for which the closed Euclidean disk of radius $3a$ embeds in the torus and lies in the control region. `fixed_profile` applies to an already specified field and `open_region` proves existence in every open nonempty region.
* `Formula` specifies the three summands on the disk, including its boundary, and zero extension elsewhere. `satellite` identifies the rotation through $\pi/3$. `raw_eq` verifies agreement with the bounded-domain formula. `Formula.support` gives the smaller support radius $5a/2$.
* `Controls` fixes the field before viscosity, time, final window, tolerance, Sobolev order, prescribed force, initial state, mean-compatible target and continuous linear observations. The force has order $\max(1,r)-1$ in space and is square integrable in time. The observations act on the solenoidal $H^r$ space and can be dependent or empty. The scalar input is smooth with compact support in the chosen open time interval.
* `StrongSolution` includes velocity uniqueness, positive-time regularity at order $\max(1,r)$ and normalized pressure in the weak momentum equation. Pressure uniqueness is almost everywhere in time for each fixed smooth test. `controlled_mean` uses constant velocity tests to prove the mean law for every time.
* `Controls.projection` gives equality of real $L^2$ projections and approximation in $H^r$ for the same terminal velocity. `Controls.agrachev` specializes to $r=1$ and zero prescribed force. `optimal` gives the least number of inputs. `no_input` uses the energy balance from rest and takes the localized field itself as a nonzero target.

The [physical definitions](../Lean/ControlFoundations/PeriodicData.lean) use real-valued components inside complex $L^2$ for Fourier analysis. The torus has period $2\pi$. The mean uses probability Haar measure. The Sobolev error includes the physical volume factor.

[The fixed-mean argument](../Lean/Planar/FixedMean/Control.lean) uses [local saturation by two rotations](../Lean/Planar/ContinuousControls/Embedded.lean), Euler returns and the [terminal approximation and observation step](../Lean/Planar/Approximation/Torus.lean). The [window argument](../Lean/Planar/Periodic/Window.lean) lets the fluid evolve freely at first. Low orders use [positive-time estimates with square-integrable forcing](../Lean/Planar/Periodic/Strong.lean). This proof works with order-one saturation and does not by itself establish the separate classification in Section 4.

## Nonlinear observations

[PeriodicMatching.lean](../Lean/SingleControl/PeriodicMatching.lean) approximates a continuous family through one finite-dimensional subspace and passes it through the free terminal interval. [PeriodicNonlinear.lean](../Lean/SingleControl/PeriodicNonlinear.lean) proves the periodic nonlinear part of Proposition 3.3, then specializes it to the order-one saturation hypothesis and to the explicit profile in `nonlinear_profile`. The map is evaluated on the ambient Sobolev space but only its restriction to the affine fibre through the target is tested. This restriction must be continuous near the target and have a surjective derivative there on zero-mean variations. The conclusion combines exact matching and Sobolev approximation by the same terminal velocity.
