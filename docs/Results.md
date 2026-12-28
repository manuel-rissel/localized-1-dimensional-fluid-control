# Controllability results

The [paper](../manuscript/One_Profile_Control.pdf) and [Lean statements](../Lean/Challenge.lean) give the precise formulations. The four main results use a single scalar control.

[Main theorem](#the-main-result) · [Interior control](#theorem-21-interior-control) · [Boundary control](#theorem-22-boundary-control) · [Periodic control](#theorem-23-periodic-control) · [Further results](#other-results-in-the-proof-library)

## The main result

**A single scalar input can steer the fluid arbitrarily close to a target velocity in $H^1$ while matching finitely many measurements of that target exactly.** The opening theorem gives two independent ways to do this in a smooth, bounded, simply connected planar domain.

1. **Interior control alone.** Choose any nonempty open region inside the domain. A scalar amplitude $\alpha(t)$ multiplies a fixed force profile $W$ supported there. Normal velocity and vorticity vanish on the entire boundary.
2. **Boundary control alone.** Choose any nonempty relatively open part of the boundary. One amplitude $\beta(t)$ multiplies a fixed pair of profiles for normal velocity and vorticity there. The prescribed body force is unchanged.

The spatial profiles are fixed before the viscosity, time, initial velocity, force, target or measurements are chosen.

Fix any positive viscosity and time $T$, a divergence-free $L^2$ initial velocity tangent to the wall and a square-integrable body force. For every divergence-free tangent $H^1$ target $v$, neighbourhood $U$ of $v$, observation map $G$ as specified below and tolerance $\varepsilon\gt 0$, each control law separately yields

$$
u(T)\in U,\qquad \lVert u(T)-v\rVert_{H^1}\lt \varepsilon,\qquad G(u(T))=G(v).
$$

The map $G$ may be any finite family of continuous linear measurements or a $C^1$ map on $U$ with surjective derivative at $v$. The smooth amplitude can have compact support in any prescribed final interval $(b,T)$ with $0\le b\lt T$.

[Opening theorem, p. 2](../manuscript/One_Profile_Control.pdf#page=2) · [Lean statement](../Lean/Challenge.lean#L376) · [Lean proof](../Lean/Solution.lean#L152)

## Theorem 2.1. Interior control

**One fixed interior profile suffices for $H^1$ approximation and exact matching of finitely many observations, with no boundary control.** In a smooth, bounded, simply connected planar domain, any closed disk of radius $3a$ with $a\gt 0$ inside the control region determines an explicit, smooth, nonzero, divergence-free three-vortex field $W$ supported in that disk.

Fix any positive viscosity and time $T$, a divergence-free tangent $L^2$ initial velocity and a square-integrable force $F$. Given a divergence-free tangent $H^1$ target $v$ and an observation map $G$, one can choose a single smooth scalar $\alpha$ such that the force $F+\alpha(t)W$ makes $\lVert u(T)-v\rVert_{H^1}$ arbitrarily small and gives $G(u(T))=G(v)$. Normal velocity and boundary vorticity vanish throughout.

The map $G$ may be any finite family of continuous linear measurements or a local $C^1$ map with surjective derivative at $v$. The amplitude can have compact support in any final interval $(b,T)$ with $0\le b\lt T$.

[Paper, p. 5](../manuscript/One_Profile_Control.pdf#page=5) · [Lean statement](../Lean/Challenge.lean#L354) · [Lean proof](../Lean/Solution.lean#L126)

## Theorem 2.2. Boundary control

**One scalar boundary input suffices for $H^1$ approximation and exact matching of finitely many observations, with no interior control.** In a smooth, bounded, simply connected planar domain, take any nonempty relatively open portion of the boundary. Choose two open arcs with disjoint closures contained in that portion. Take smooth unit-mass densities $f,g$ positive on the respective arcs and zero elsewhere. The boundary conditions are

$$
(u\cdot n,\mathrm{curl}(u))=\alpha(t)(g-f,f).
$$

For any positive viscosity and time $T$, start from any divergence-free tangent $L^2$ velocity and leave the prescribed square-integrable force unchanged. Given a divergence-free tangent $H^1$ target $v$ and an observation map $G$, one can choose $\alpha$ to make $\lVert u(T)-v\rVert_{H^1}$ arbitrarily small and achieve $G(u(T))=G(v)$. The map $G$ may be any finite family of continuous linear measurements or a local $C^1$ map with surjective derivative at $v$.

The amplitude can be smooth and compactly supported in any final interval $(b,T)$ with $0\le b\lt T$. For any $\zeta\gt 0$, it can also satisfy

$$
\int_0^T\alpha(t)\ \mathrm{d}t=0,\qquad \sup_{0\le t\le T}\left|\int_0^t\alpha(s)\ \mathrm{d}s\right|\lt \zeta .
$$

Thus the cumulative signed volume through each arc stays below $\zeta$ in magnitude and returns to zero at $T$.

[Paper, p. 6](../manuscript/One_Profile_Control.pdf#page=6) · [Lean statement](../Lean/Challenge.lean#L368) · [Lean proof](../Lean/Solution.lean#L144)

## Theorem 2.3. Periodic control

**On the flat two-dimensional torus, a single localized force profile gives $H^r$ approximation and exact matching of finitely many observations for every integer $r\ge 0$ at the prescribed mean.** Every nonempty open region contains a disk in a flat chart. Each such disk and each orthogonal frame, including a reflected frame, determine a smooth, divergence-free, mean-zero three-vortex field $W$ supported there. The same $W$ works for every order $r$.

For any positive viscosity and time $T$, take a real divergence-free $L^2$ initial velocity $u_0$ and a real force $F\in L^2(0,T;H^{\max(1,r)-1})$. Given an observation map $G$ and a divergence-free $H^r$ target $v$ satisfying

$$
\bar v=\bar u_0+\int_0^T\bar F(t)\ \mathrm{d}t,
$$

one can choose a smooth scalar $\alpha$ such that $F+\alpha(t)W$ makes $\lVert u(T)-v\rVert_{H^r}$ arbitrarily small and gives $G(u(T))=G(v)$. The control may have compact support in any final interval $(b,T)$ with $0\le b\lt T$. Any finite family of continuous linear measurements is allowed. For a local $C^1$ map $G$, its derivative at $v$ must be onto when restricted to mean-zero variations.

[Paper, p. 7](../manuscript/One_Profile_Control.pdf#page=7) · [Lean statement](../Lean/Challenge.lean#L577) · [Lean proof](../Lean/Solution.lean#L883)

## Solution spaces, pressure and the evolution of the mean

On a bounded domain, the velocity is continuous in $L^2$, square-integrable in time in $H^1$ and has additional curl regularity at positive times. Green identities impose the boundary traces. Each control law gives a unique velocity in `Flow` and a distributional pressure of zero spatial mean. The space-time formulation constructs an $L^2$ time-slice representative of the force and proves equality of the two $L^2$ norms.

On the torus of period $2\pi$, the control profile has zero mean, so $\bar u(t)=\bar u_0+\int_0^t\bar F(s)\ \mathrm{d}s$ throughout. The Sobolev norm uses ordinary area measure, with a factor $2\pi$ converting the norm computed with probability Haar measure. The velocity is unique among solutions satisfying `Energy`, which includes the energy balance. Away from time zero it is continuous in $H^{\max(1,r)}$ and square-integrable in the next order. The normalized pressure is unique almost everywhere in time for each smooth test separately.

## Other results in the proof library

The seven results below are proved in [Lean/Solution.lean](../Lean/Solution.lean) and included in the Lean audit. The Palomar comparison covers only the four main theorems.

### Remark 1.1. Regional measurements

**A control can match a target’s regional mean velocity exactly while approximating the full target in $H^1$.** On a smooth, bounded, simply connected planar domain, the mean velocity on any measurable region of positive area is a continuous linear observation. The bounded-domain controllability theorems therefore apply to it without a rank condition, using either interior control alone or boundary control alone.

Finite linear combinations of regional kinetic energy, enstrophy and mean velocity define a smooth observation map. If its derivative at the target is onto, the control can match all the prescribed target readings at once. Regions may overlap. The formal definition assigns zero mean velocity to a null set.

[Paper, p. 3](../manuscript/One_Profile_Control.pdf#page=3) · [`Bounded.regional_observations`](../Lean/Solution.lean#L608)

### Lemma 3.1. Recovering velocity from vorticity

**An $L^2$ estimate on the vorticity error gives an $H^1$ estimate on the velocity error.** On a smooth, bounded, simply connected planar domain, curl is a continuous linear isomorphism from the divergence-free $H^1$ velocities tangent to the wall onto scalar $L^2$. Every square-integrable vorticity determines a unique such velocity.

Velocities reconstructed from smooth vorticities compactly supported in the interior are dense in this $H^1$ space. This reconstruction lemma lets a control proof pass from vorticity approximation to velocity approximation. The [full library](Manuscript.md) also treats prescribed nonzero normal data.

[Paper, p. 11](../manuscript/One_Profile_Control.pdf#page=11) · [`Bounded.curl_inversion`](../Lean/Solution.lean#L179)

### Corollary 6.4. Control by Fourier modes

On the flat two-dimensional torus, let $Z$ be a finite set of nonzero integer frequencies closed under negation. Give the divergence-free sine and cosine modes at these frequencies independent smooth time coefficients compactly supported in $(0,T)$. These controls give $H^r$ approximation for every integer $r\ge 0$ together with exact matching of finitely many observations **if and only if the frequencies generate $\mathbb{Z}^2$ over the integers and include two different lengths**.

For every admissible initial state and force, the target mean must equal the initial mean plus the time integral of the force mean. Continuous linear observations are unrestricted. A local $C^1$ observation map must have surjective derivative at the target on mean-zero variations. This is the equivalence of (i) and (iii). The [full proof](../Lean/SingleControl/Theorems/FourierCriterion.lean#L90) also relates both conditions to local saturation.

[Paper, p. 39](../manuscript/One_Profile_Control.pdf#page=39) · [`Flat.fourier_control`](../Lean/Solution.lean#L1022)

### Theorem 7.1. The reflection criterion

In a smooth, bounded, simply connected planar domain, let $f,g$ be smooth unit-mass inlet and outlet densities, positive on their respective open arcs and zero elsewhere, with disjoint arc closures. Let $\varphi$ be a smooth vorticity profile vanishing off the inlet. Assume $\varphi f'$ is nonzero somewhere, with the derivative taken in arclength. One scalar $\alpha(t)$ prescribes normal velocity and vorticity as $\alpha(t)(g-f,\varphi)$, with no interior control.

**The following four conditions are equivalent.**

1. **Absence of a reflection.** No line reflection preserves the domain and $g-f$ while sending $\varphi$ to $-\varphi$.
2. **Local saturation.** On some inlet subarc where $f'$ is nonzero, the single input can approximate in $H^1$ the terminal velocities obtained by adding any finite list of independently driven smooth vorticity profiles compactly supported there. The comparison uses a variational endpoint with a harmonic lift. Approximation is uniform over compact families of data, preserves total normal displacement and approximates cumulative displacement uniformly in time.
3. **Boundary controllability.** For individual data, one can approximate any admissible target in $H^1$ and simultaneously match finitely many continuous linear observations or a local $C^1$ map with surjective derivative at the target. Separately, for an $L^2$ ball of initial velocities and compact sets of forces and targets, a continuous family of controls depending only on the target gives uniform $H^1$ approximation. In each case the smooth controls can have compact support in any final time window, zero integral and an arbitrarily small time primitive.
4. **Detection from rest.** For some positive viscosity and time, starting from rest with zero body force, a smooth input of zero integral gives a terminal velocity with nonzero $L^2$ pairing against the divergence-free tangent field of constant curl one.

[Paper, p. 41](../manuscript/One_Profile_Control.pdf#page=41) · [`Bounded.reflection_criterion`](../Lean/Solution.lean#L456)

### Corollary 7.2. An inlet integral sufficient for control

Let $f$ be a smooth unit-mass density positive on an inlet of length $L$, and let $\varphi$ be a smooth inlet vorticity profile. Both vanish off the inlet. Measure arclength $s$ from one end of the inlet. Assume that the moment $\int_0^L (s-L/2)f'(s)\varphi(s)\ \mathrm{d}s$ is nonzero.

**For every admissible outlet density $g$, the single boundary control $\alpha(t)(g-f,\varphi)$ gives $H^1$ approximation with exact matching of finitely many observations for individual data.** This holds in every smooth, bounded, simply connected planar domain and every admissible placement of the arcs. The observations can be continuous linear measurements or a local $C^1$ map with surjective derivative at the target. Controls depending continuously on the target alone also give uniform $H^1$ approximation on $L^2$ balls of initial velocities and compact sets of forces and targets.

The nonzero moment rules out a reflection preserving the domain and $g-f$ while reversing $\varphi$. It also implies local saturation by independent inlet vorticity profiles and a nonzero response from rest against the field of curl one.

[Paper, p. 43](../manuscript/One_Profile_Control.pdf#page=43) · [`Bounded.integral_criterion`](../Lean/Solution.lean#L472)

### Corollary 7.2. Genericity of the inlet condition

Fix inlet and outlet arcs with disjoint closures in the boundary of a smooth, bounded, simply connected planar domain. Let $f,g$ be smooth unit-mass densities positive precisely on the respective arcs and $\varphi$ a smooth vorticity profile vanishing off the inlet. With $s$ the inlet arclength and $L$ the inlet length, **the condition $\int_0^L(s-L/2)f'(s)\varphi(s)\ \mathrm{d}s\ne 0$ holds on an open dense set** in the relative smooth topology. This holds jointly, with $f$ fixed, with both densities fixed, or with nonzero $\varphi$ fixed even if $g$ is fixed as well.

The integral criterion then gives $H^1$ approximation by the single boundary input $\alpha(t)(g-f,\varphi)$. For individual data the same terminal state can exactly match finitely many continuous linear measurements or a local $C^1$ map with surjective derivative at the target. Uniform approximation also holds on initial $L^2$ balls and compact sets of forces and targets. The open dense set is defined by a sufficient test for control.

[Paper, p. 43](../manuscript/One_Profile_Control.pdf#page=43) · [`Bounded.generic_moment`](../Lean/Solution.lean#L520)

### Corollary 7.4. A fixed combination of profiles

In a smooth, bounded, simply connected planar domain, let $f,g$ be smooth unit-mass densities positive on the respective inlet and outlet arcs and zero elsewhere. The arcs have disjoint closures. Let $q$ be smooth, vanish off these arcs and have integral zero. Assume $R=q/(g-f)$ is bounded on the open arcs and strictly monotone on the inlet. A constant $\lambda$ is admissible if $\lambda+R$ is strictly positive throughout both arcs or strictly negative throughout both. Fix this $\lambda$ in advance. A single amplitude $\alpha(t)$ prescribes normal velocity $\alpha(t)(q+\lambda(g-f))$ and vorticity $\alpha(t)\varphi$.

**For each nonzero smooth vorticity profile $\varphi$ vanishing off the inlet, at most one admissible $\lambda$ fails to give controllability.** A working parameter exists. Outside one countable exceptional set, every admissible $\lambda$ works for every such $\varphi$.

For each successful choice, boundary control alone gives $H^1$ approximation and exact matching of finitely many observations for individual data. The observations can be continuous linear measurements or a local $C^1$ map with surjective derivative at the target. Controls depending continuously on the target alone also give uniform $H^1$ approximation on initial $L^2$ balls and compact sets of forces and targets. The amplitude can have zero integral and an arbitrarily small time primitive.

[Paper, p. 44](../manuscript/One_Profile_Control.pdf#page=44) · [`Bounded.fixed_combination`](../Lean/Solution.lean#L584)

## Reading the proofs

The [manuscript guide](Manuscript.md) has 48 entries. The [supporting guide](Supporting.md) covers 103 arguments, constructions and examples. They include [Theorem 8.1](../Lean/SingleControl/Theorems/Reversal.lean) and its [signed form](../Lean/SingleControl/Theorems/ZeroTrace.lean). The [definition guide](../DESIGN.md) connects the mathematical statements to the underlying Lean library.
