# Section 12. Short injection of wall vorticity

Import [SingleControl.InjectFinal](../Lean/SingleControl/InjectFinal.lean). Names below are in `SingleControl.Injection`.

[simultaneous_injection](../Lean/SingleControl/InjectFinal.lean) proves the injection and instantaneous rearrangement step of simultaneous approximation. Its wall profile $\psi$ is smooth on the plane, nonnegative on the wall and nonzero at some wall point. No heat asymptotics, matrix invertibility or tiling hypotheses are needed.

Take a finite-dimensional real normed space $E$, a linear map $L:E\to L^2(\Omega)$ whose values admit continuous representatives on $\overline\Omega$, and a compact target parameter set $W\subset E$. Fix a compact family of body forces on $[0,b]$, a primitive bound $\eta>0$ and a velocity tolerance $\zeta>0$. The theorem gives $\theta>0$ and, for every sufficiently small $r>0$, the following choices common to all data.

* A linear family of smooth signals $\alpha_y$ has common compact support inside $(0,r^2)$. All time derivatives are jointly continuous in the parameter and time. For $y\in W$ the absolute value of the primitive of $\alpha_y$ stays below $\eta$.
* A Hamiltonian motion $f$ with inverse $g$ acts on vorticity by composition with $g$. For any $y\in W$, any force in the family and incoming vorticity of norm at most $\theta$, there exists a weak vorticity solution $\omega$ on the final interval of length $r^2$ with trace $\alpha_y(t)\psi$. Here $t$ is local time. Every $x'$ within $\theta$ of its terminal value satisfies
$$
 \|K(x'\circ g-Ly)\|_{L^2(\Omega)} \lt \zeta .
$$

[Reaches and hamiltonian_injection](../Lean/SingleControl/InjectHamilton.lean) give the statement for a bounded set of target coordinates. [InjectBasis](../Lean/SingleControl/InjectBasis.lean) and [InjectCoordinates](../Lean/SingleControl/InjectCoordinates.lean) adjoin the constant mode and subtract the means of a finite list of representatives. [InjectSupport](../Lean/SingleControl/InjectSupport.lean) gives common support and continuity of every derivative by finite-dimensional linearity. [InjectTrace](../Lean/SingleControl/InjectTrace.lean) shows that the trace in the weak equation may use the given $\psi$ itself.

## Short signals and the heat solution

[packet_injection](../Lean/SingleControl/InjectPackets.lean) constructs the wall heat packets and the nonlinear evolution for a fixed smooth wall profile $\psi$, **without a heat-profile estimate as an assumption**. It accepts any finite list of smooth windows $b_j$ supported compactly inside $(0,1)$ and any fixed bound on $\|c\|$. For each sufficiently small $r$, the construction gives one heat packet $P_j$ for each window. The trace during injection in local time is
$$
  \psi(y)\frac1r \sum_j c_j b_j(1-t/r^2).
$$
The amplitudes are smooth with support strictly inside $(0,r^2)$, continuous in the coefficients at each time, and their primitives have absolute value at most $B r$. The error estimate below holds with $P(t)=\sum_j c_jP_j(t)$ simultaneously for the entire coefficient ball. [InjectSignal](../Lean/SingleControl/InjectSignal.lean) and [InjectTrain](../Lean/SingleControl/InjectTrain.lean) give the temporal estimates. [InjectLinear](../Lean/SingleControl/InjectLinear.lean) proves superposition for the wall heat equation and uniqueness by the maximum principle. The trace in Lean uses a smooth spatial extension agreeing with $\psi$ on the frontier.

## The nonlinear error

[compact_injection](../Lean/SingleControl/InjectCompact.lean) treats a compact family of body forces on $[0,b]$ at viscosity one. For any $\varepsilon>0$, all sufficiently small $r>0$ work on the last interval of length $r^2$. The incoming vorticity must have norm at most $\min(1,\varepsilon/2)$. For each admissible heat profile $P$, the proof constructs a solution $\omega$ with
$$
 \sup_{0\le t\le r^2}\|\omega(t)-P(t)\|_2 \lt \varepsilon .
$$
Here time is measured from $b-r^2$ and the body force is evaluated at $b-r^2+t$. The compactness argument uses [force_tail](../Lean/SingleControl/InjectCompact.lean) and the uniform absolute continuity estimate in [ResetEvolutionCompact](../Lean/SingleControl/ResetEvolutionCompact.lean).

[short_injection](../Lean/SingleControl/InjectShort.lean) proves the quantitative estimate before the choice of the radius. For incoming vorticity $x$, the squared error is at most
$$
 \|x\|_2^2 + 2C\sqrt r + 2\int_0^{r^2}\|F(t)\|_2^2\,dt .
$$
The profile is a solution of the wall heat equation with zero initial value and the prescribed vorticity trace. Its required bounds are
$$
 \|KP(t)\|_2\|P(t)\|_2\le A,\qquad
 \int_0^{r^2}\|P(t)\|_4^2\,dt\le B\sqrt r.
$$
The constants $A,B$ are independent of the incoming vorticity, force and radius.

[kinetic and mixed_profile](../Lean/SingleControl/InjectPressure.lean) derive these two bounds from an $O(1/r)$ bound on the trace and on the sum of the squared vorticity norm and integrated dissipation. The Dirichlet Poisson equation and the weak flux equation give
$\|KP(t)\|_2^2\le t\int_0^{r^2}\|\nabla P\|_2^2$.
The maximum principle and $\|P\|_4^2\le\|P\|_\infty\|P\|_2$ give the time integral. This proof avoids a pointwise bound on the reconstructed velocity.

## Proof of existence

[InjectEquation](../Lean/SingleControl/InjectEquation.lean) specifies the conclusion by the original weak vorticity equation, the nonzero trace in the lifted Dirichlet graph, continuity into $L^2$, square-integrable gradients and square-integrable total flux. The velocity is the zero-normal-trace inverse of curl. The proof expands the advection term and reconstructs the equation from $P$ and a homogeneous correction $Z$.

[InjectHeat](../Lean/SingleControl/InjectHeat.lean) and [InjectMixed](../Lean/SingleControl/InjectMixed.lean) estimate the homogeneous response to a space-time flux. [InjectProduct](../Lean/SingleControl/InjectProduct.lean) and [InjectLoad](../Lean/SingleControl/InjectLoad.lean) apply the fourth-power velocity estimate also to scalars with nonzero trace. [InjectQuadratic](../Lean/SingleControl/InjectQuadratic.lean) estimates the full transport of $P+Z$ and differences of such terms. [InjectFixed](../Lean/SingleControl/InjectFixed.lean) and [InjectSolve](../Lean/SingleControl/InjectSolve.lean) use a contraction on a unit ball of square-integrable fluxes. The contraction argument is a variation on the manuscript's direct energy test of the correction.

## Construction of the heat packets

[InjectDepth](../Lean/SingleControl/InjectDepth.lean) uses the smooth defining function supplied by the domain, negative inside, zero on the boundary and with unit gradient there. [InjectVolume](../Lean/SingleControl/InjectVolume.lean) tests against $r\arctan(d/r)$ on the plane to prove
$$
  \int \frac{|\nabla d|^2}{1+(d/r)^2}
     = -\int r\arctan(d/r)\,\Delta d .
$$
The right side is $O(r)$. The integrand on the left is bounded below by $1/8$ in the interior strip $|d|\le r$ for sufficiently small $r$. This proves the required volume bound.

[InjectField](../Lean/SingleControl/InjectField.lean) uses a smooth cutoff $\phi$ supported on $[-1,1]$ with $\phi(0)=0$ and $\phi'(0)=1$. Define
$$
 V_r=r\phi(d/r)\,\psi\nabla d,\qquad q_r=\mathop{\mathrm{div}} V_r .
$$
Then $q_r=\psi$ on the wall. [InjectLayer](../Lean/SingleControl/InjectLayer.lean) bounds $V_r/r$, $q_r$ and $r\nabla q_r$ together using compactness in the normalized variables. [InjectRestriction](../Lean/SingleControl/InjectRestriction.lean) identifies the weak divergence and [scaled_lifts](../Lean/SingleControl/InjectCollar.lean) gives
$$
 \|V_r\|_2^2\le K r^3,\qquad \|q_r\|_2^2\le Kr,\qquad
 \|\nabla q_r\|_2^2\le K/r.
$$

[InjectLift](../Lean/SingleControl/InjectLift.lean) and [InjectWall](../Lean/SingleControl/InjectWall.lean) add $a(t)q_r$ to a homogeneous Dirichlet heat solution driven by the flux $a'(t)V_r-a(t)\nabla q_r$. The resulting heat solution has the desired initial and boundary values. [heat_profile](../Lean/SingleControl/InjectScale.lean) proves the squared norm and dissipation bounds from $|a|\le B/r$ and $|a'|\le B/r^3$. [scaled_injection](../Lean/SingleControl/InjectScaled.lean) applies the nonlinear estimate to those heat solutions.

## Selection by nested collars

The manuscript uses half-line asymptotics and a Vandermonde determinant to separate pulses of different ages. The proof of [geometric_injection](../Lean/SingleControl/InjectGeometric.lean) instead tests the physical packets against a family of nested collars. This gives uniformly bounded coefficients for the same finite targeting problem.

1. [InjectGreen](../Lean/SingleControl/InjectGreen.lean) and [InjectPair](../Lean/SingleControl/InjectPair.lean) identify the boundary pairing in the weak graph. With $d$ the normalized defining function, set $m=\int_\Omega\mathop{\mathrm{div}}(\psi\nabla d)$. [InjectRise](../Lean/SingleControl/InjectRise.lean) and [InjectOutward](../Lean/SingleControl/InjectOutward.lean) test a smooth vector field against a transition concentrated at the wall. An outward field has nonnegative divergence integral. If $m=0$, comparison with large multiples of $\psi\nabla d$ shows that $\psi$ satisfies the weak zero-trace identity. The classical wall value theorem then forces $\psi$ to vanish on the wall. This proves $m>0$ in [InjectFlux](../Lean/SingleControl/InjectFlux.lean).
2. [InjectUnit](../Lean/SingleControl/InjectUnit.lean) takes one nonnegative smooth age window of integral one. Denote by $q_t$ the heat output from zero after duration $t^2$ with that window scaled to thickness $t$. Test with $\Theta=Kt\,\phi(d/(Kt))$ using the cutoff above. [InjectTest](../Lean/SingleControl/InjectTest.lean) and [InjectProbe](../Lean/SingleControl/InjectProbe.lean) yield
$$
 |\langle\Theta,q_t\rangle + tm|^2
 \le \|\Delta\Theta\|_2^2 Mt^3 \le CMt^2/K .
$$
Choosing $K$ large, using positivity of $q_t$ and $|\Theta|\le C Kt$, gives a uniform strictly positive lower bound for its mass $m_t$ in [InjectLower](../Lean/SingleControl/InjectLower.lean).
3. For a smooth cutoff $\chi$ supported on $[-1,1]$ with $\chi(0)=1$, let $p(R,t)=\int_\Omega\chi(d/R)q_t$. [InjectWindow](../Lean/SingleControl/InjectWindow.lean) and [InjectSeparate](../Lean/SingleControl/InjectSeparate.lean) prove
$$
 |p(R,t)|^2\le CM R/t,\qquad |m_t-p(R,t)|^2\le CM t/R.
$$
The first estimate follows from the strip volume and the heat energy bound. For the second, use the zero-trace test $1-\chi(d/R)$ in the weak heat equation.
4. [InjectShift](../Lean/SingleControl/InjectShift.lean) identifies the age window $a(s/\sigma^2)/\sigma$ at thickness $r$ with the original window $a$ at thickness $\sigma r$ after an initial idle time. This normalization uses a fixed scalar multiple of a unit-integral age window. Take $\sigma_j=\delta^j$, use the constant first row, and take the remaining probes at radii $K\sigma_i r$. The estimates above, first with large $K$ and then small $\delta$, approximate the matrix with entry $m_{\sigma_j r}$ for $i\le j$ and zero otherwise. [InjectCumulative](../Lean/SingleControl/InjectCumulative.lean) divides each column by its positive mass and uses stability of the upper-triangular matrix of ones on and above the diagonal. [InjectRadii](../Lean/SingleControl/InjectRadii.lean) and [InjectEntries](../Lean/SingleControl/InjectEntries.lean) apply the result to the physical packets.

## Kernel construction and the alternative polynomial tests

[physical_packets and packet_endpoint](../Lean/SingleControl/InjectEndpoint.lean) separate construction of the heat outputs from the subsequent choice of coefficients. Uniqueness at the wall shows that the heat outputs do not depend on the chosen extensions of $\psi$.

[age_averaging](../Lean/SingleControl/InjectAveraging.lean) is **conditional on the uncut heat moment asymptotics**. [MomentLimit](../Lean/SingleControl/InjectChoice.lean) specifies the inputs. The matrix of pairings with $(\rho/r)^{2i}$ has a prescribed limit before the cutoff, and one additional absolute moment of each column is uniformly bounded for each row. For nonnegative packets [InjectPositive](../Lean/SingleControl/InjectPositive.lean) reduces these assumptions to entrywise convergence through one extra row. Here $\rho$ denotes the boundary depth. The target generators are bounded measurable functions, with constant first function and all subsequent means zero.

* [InjectTrim](../Lean/SingleControl/InjectTrim.lean) cuts the nonconstant polynomial tests off smoothly outside $|\rho|\le 2 R r$. [InjectTail](../Lean/SingleControl/InjectTail.lean) bounds the error per matrix entry by $B/R^2$. [InjectCutoff](../Lean/SingleControl/InjectCutoff.lean) fixes $R$ before choosing the physical thickness $r$. Its use of stability of the limiting matrix gives a common bound on the inverse.
* [InjectCenter](../Lean/SingleControl/InjectCenter.lean) subtracts the spatial means of the nonconstant rows and multiplies them by a fixed small positive number. [InjectRows](../Lean/SingleControl/InjectRows.lean) proves the resulting determinant stays nonzero and bounds the coefficients explicitly by undoing the row operations on the target vector. This argument needs no rate for the means. [InjectKernel](../Lean/SingleControl/InjectKernel.lean) gives positivity, unit marginals, boundedness and exact recovery by the kernel.
* [InjectTransfer](../Lean/SingleControl/InjectTransfer.lean) identifies this average with the bounded transfer operator on $L^2$. Its norm is at most one, so the nonlinear error estimate also holds for the averaged output. [InjectMotion](../Lean/SingleControl/InjectMotion.lean) uses the compact set of linear heat outputs to choose one spatial map. A further contraction estimate handles errors from the nonlinear evolution and from any subsequent realization of the wall signal.
* [Choice.average and Choice.motion](../Lean/SingleControl/InjectAveraging.lean) apply this to the actual nonlinear solutions. The general motion result takes a class closed under composition, containing the identity and admitting arbitrarily fine tilings. [Hamiltonian](../Lean/SingleControl/Hamiltonian.lean) and [Tiling](../Lean/SingleControl/Tiling.lean) supply these properties for the final theorem. Its estimate is in the velocity energy norm. The chosen map and profile work simultaneously for all forces, sufficiently small incoming vorticities and all targets in the given coefficient ball.

## Scope of the result

The injection theorem proves existence of a weak vorticity solution at viscosity one, with zero normal velocity and a prescribed vorticity trace. The primitive estimate concerns this auxiliary trace signal. [IdealEndpoint](IdealEndpoint.md) composes it with the initial reset and final free regularization. [JointWall](JointWall.md) combines this estimate with the trace and positive-time motion realizations while retaining zero total integral. The half-line asymptotics in the manuscript remain unverified by this alternative argument.
