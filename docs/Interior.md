# Interior control on a bounded domain

## The proof of Theorem 2.1

[Theorem 2.1](../Lean/SingleControl/Theorems/PrimalWall.lean) starts from [mixed stress on an overlap](../Lean/SingleControl/Theorems/PrimalWallLens.lean). The [moment calculation](../Lean/SingleControl/Theorems/PrimalWallMoments.lean) uses localized transport to bound the quotient rank and removes the finite exceptional set. [Euler returns](../Lean/SingleControl/Theorems/PrimalWallShift.lean) approximate the required shifts in energy. A [short free interval](../Lean/SingleControl/Theorems/PrimalWallCoast.lean) gives shifts in the strong topology, so the proof can apply local matching to a continuous family of strong endpoints. The [separate sequence argument](../Lean/SingleControl/Theorems/SequenceBounded.lean) permits approximation before the terminal time.

## Explicit construction and common data

The main entry point is [SingleControl.Interior.interior_control](../Lean/SingleControl/InteriorFormula.lean). It takes the centre and scale as inputs. For every closed Euclidean disk of radius $3a$ inside the control set, the theorem uses exactly one fixed force profile. The user may prescribe a left endpoint $0\le b \lt T$ for the control window. Choosing $b=0$ gives Theorem 2.1.

## Statement and data

* [Interior.lean](../Lean/SingleControl/Interior.lean) defines a smooth bounded simply connected domain by local defining functions. The proof supplies the entire boundary to the auxiliary chart construction. No boundary parametrization or wall controls occur in the conclusion. The theorem `any_region` chooses a valid disk in each nonempty open subset.
* [InteriorFormula.lean](../Lean/SingleControl/InteriorFormula.lean) defines the field from the glued exponential, the two radial cutoffs and the bump at the centre rotated by $\pi/3$. The identity `formula_eq` matches the pointwise field in [Planar.Field](../Lean/Planar/Field.lean), including the factors $2a, 5a/2, a/20, a/10, a/1000$. The support of the whole profile lies in the closed disk of radius $5a/2$.
* The notation in [Boundary.Spatial](../Lean/Boundary/Spatial.lean) uses `H Ω` for the ambient vector $L^2$ space. The paper's $H$ corresponds to `Solenoidal Ω`. The equivalence `orthogonal_iff` tests against the weak gradient of every scalar in $H^1$, including those with nonzero boundary values. The space `X Ω` is $V$ with the graph norm of the value and its two weak derivatives. The prescribed force uses the Bochner representation $L^2((0,T);L^2(Ω;ℝ^2))$.
* [InteriorEnergy.lean](../Lean/SingleControl/InteriorEnergy.lean) defines `Solves`. It requires the variational velocity on the full time interval, a continuous strong representative at positive times, the vorticity equation on each positive-time tail and the distributional momentum equation. The homogeneous normal and curl traces are interpreted through the gradient and Green identities. Velocity uniqueness is pointwise in $L^2$ and almost everywhere in $V$. The same terminal velocity must satisfy the strict error bound and all observations. Linear observations may be dependent and the proof also allows an empty family.

## Proof and scope

[weighted_saturation](../Lean/SingleControl/Interior.lean) rescales each vortex independently by any nonzero real factor, as in Remark 5.4. Both required angular velocities may have either sign. It uses the translated rotation rule, first moving the two smaller fields together and then rotating the smallest one alone. The original support radius $a/1000$ is below $R/8$ for $R=a/20$. The proof therefore uses the existing two-rotation construction on a disk separated from the initial seed. This particular argument does not require the full $R/4$ bound in Theorem 5.3.

The proof works in the constant-force $H^1$ Euler return space from Definition 4.1. [FixedWall](../Lean/Planar/FixedWall/Control.lean) passes from local interactions to approximation with fixed physical data, including the missing angular moment on a disk. The linear assertion invokes the compact-family correction in Proposition 3.3. The lemma `joining` then identifies the free prefix and controlled final segment with the unique velocity on the original clock.

[InteriorFamilies.lean](../Lean/SingleControl/InteriorFamilies.lean) proves `compact_family` and `nonlinear_of_saturation` for any finite locally saturating family of smooth compactly supported fields. For the specified single field, `interior_families` and `interior_nonlinear` discharge this hypothesis. The control coefficients have common compact support and every time derivative is jointly continuous in the compact metric parameter and time. [InteriorMatching.lean](../Lean/SingleControl/InteriorMatching.lean) corrects nonlinear observations by Brouwer's theorem on a ball in the finite-dimensional output space. Continuity in a neighbourhood and an onto derivative at the target suffice, so the conclusion applies to the stated $C^1$ maps.

These arguments establish the bounded interior control conclusions independently of the full four-space classification in Theorem 4.2. They do not establish that classification or the separate boundary-control assertions.
