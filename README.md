# Localised one-dimensional interior or boundary controls for the incompressible Navier–Stokes system

[![Build and verify](https://github.com/manuel-rissel/localized-1-dimensional-fluid-control/actions/workflows/check.yml/badge.svg?branch=main)](https://github.com/manuel-rissel/localized-1-dimensional-fluid-control/actions/workflows/check.yml)
[![Comparators](https://github.com/manuel-rissel/localized-1-dimensional-fluid-control/actions/workflows/comparators.yml/badge.svg?branch=main)](https://github.com/manuel-rissel/localized-1-dimensional-fluid-control/actions/workflows/comparators.yml)

This repository contains the [paper](manuscript/One_Profile_Control.pdf) ([Hexagon v1](https://hexagonmath.org/2612.10934v1)) and a Lean 4 formalization of its four main theorems and other results using Mathlib.

The paper presents proposed proofs obtained with ChatGPT Astra 6.3 in chat mode. Vahagn Nersesyan and Manuel Rissel refined and selected the material over one to two weeks of conversations with the model, then revised it with the help of ChatGPT Astra 6.3 via Codex. Under the authors’ direction, ChatGPT Astra 6.3 wrote the Lean code with contributions from Codex. Most of this work has not yet been refereed by human mathematicians.

## The main result

Let $\Omega\subset\mathbb{R}^2$ be a smooth bounded simply connected domain and fix $\omega\subset\Omega$ and $\Gamma\subset\partial\Omega$ as nonempty open sets in the respective topologies. On $(0,T)\times\Omega$ we consider the Navier–Stokes equations

```math
\begin{gathered}
\partial_t u-\nu\Delta u+(u{\cdot}\nabla)u+\nabla p=F+\mathbf{1}_{\omega}\!\eta,\\
\mathrm{div}\,u=0,\qquad u(0)=u_0,
\end{gathered}
```

with boundary conditions

```math
(u\cdot n,\vartheta)=
\begin{cases}
(b_{\mathrm{nor}},b_{\mathrm{curl}}) & \text{on }\Gamma,\\
(0,0) & \text{on }\partial\Omega\setminus\Gamma.
\end{cases}
```

Here $u$ is the velocity, $p$ the pressure, $\nu\gt 0$ the viscosity, $F$ a prescribed force and $n$ the outward unit normal. The vorticity is $`\vartheta=\mathrm{curl}\,u=\partial_1u_2-\partial_2u_1`$.

### The two control laws

We can use either of the two control laws

```math
(\eta,b_{\mathrm{nor}},b_{\mathrm{curl}})(t)=\alpha(t)(W,0,0)\quad\mathbf{OR}\quad(\eta,b_{\mathrm{nor}},b_{\mathrm{curl}})(t)=\alpha(t)(0,g-f,f),
```

where the scalar amplitude $\alpha\colon[0,T]\to\mathbb{R}$ can be chosen to drive the system arbitrarily close to a prescribed target at time $T$.

The smooth divergence-free field $W$ [(see (2.1) in the paper)](manuscript/One_Profile_Control.pdf#page=5) is supported in $\omega$. For the boundary control, choose open arcs $I,O \subset \Gamma$ with disjoint closures contained in $\Gamma$ and nonnegative $f,g\in C^\infty(\Gamma)$ satisfying

```math
\{f\gt 0\}=I,\quad \{g\gt 0\}=O,\quad \int_I f\,\mathrm{d}s=\int_O g\,\mathrm{d}s=1,
```

where $s$ denotes arclength. The profiles $W$, $f$ and $g$ are fixed independently of $\nu$, $T$, $F$ and $u_0$.

<p align="center">
  <img src="docs/control-profiles.png" width="680" alt="Left, a fixed interior force in a disk. Right, inflow on the boundary arc I and outflow on the arc O for a positive amplitude.">
</p>

**Figure 1.** The force $W$ is supported in a disk $B\subset\omega$. On the right, $I,O\subset\Gamma$. The arrows indicate inflow on $I$ and outflow on $O$ for $\alpha\gt 0$.

### Main theorem

Let $H$ be the space of divergence-free $L^2$ velocities tangent to $\partial\Omega$ in the weak sense and set $V=H\cap H^1(\Omega;\mathbb{R}^2)$.

Let $\nu,T,\varepsilon\gt 0$, $k \geq 1$, $F\in L^2((0,T)\times\Omega;\mathbb{R}^2)$, $u_0\in H$ and $v\in V$. Let $G \in C^1(\mathcal{N}_v; \mathbb{R}^k)$ for a neighborhood $\mathcal{N}_v$ of $v$ in $V$ such that $DG(v)\colon V\to\mathbb{R}^k$ is onto.

For each control law, there exists $\alpha\in C_c^\infty(0,T)$ such that $u(T)\in\mathcal{N}_v$ and

```math
\lVert u(T)-v\rVert_{H^1}\lt\varepsilon,\quad G(u(T))=G(v).
```

### Example visualization

<p align="center">
  <img src="docs/boundary-control.webp" width="680" alt="Boundary control steers four cells toward a southern vortex. The inlet and outlet reverse as the signal changes sign. The final relative H¹ error is 4.2%.">
</p>

<p align="center">
  <a href="docs/boundary-control.zip?raw=true" title="Download the standalone HTML simulation as a ZIP file">Get the full (AI-generated) interactive simulation</a>
</p>

## The four theorems in Lean

| PDF | Lean statement and proof |
|:---:|---|
| [p. 2](manuscript/One_Profile_Control.pdf#page=2) | [Main theorem. Either control alone](Lean/Challenge.lean#L376) · [`Bounded.localized_control`](Lean/Solution.lean#L152) |
| [p. 5](manuscript/One_Profile_Control.pdf#page=5) | [Theorem 2.1. Interior control](Lean/Challenge.lean#L354) · [`Bounded.interior_control`](Lean/Solution.lean#L126) |
| [p. 6](manuscript/One_Profile_Control.pdf#page=6) | [Theorem 2.2. Boundary control](Lean/Challenge.lean#L368) · [`Bounded.boundary_control`](Lean/Solution.lean#L144) |
| [p. 7](manuscript/One_Profile_Control.pdf#page=7) | [Theorem 2.3. Periodic control](Lean/Challenge.lean#L577) · [`Flat.periodic_control`](Lean/Solution.lean#L883) |

See the [theorem guide](docs/Results.md) for precise hypotheses, bounds on the volume transported through the boundary and [seven further results](docs/Results.md#other-results-in-the-proof-library). The [manuscript index](docs/Manuscript.md) follows the paper section by section.

## What the checks establish

Lean’s kernel checked the proof library locally. The [axiom audit](scripts/audit.py) found only `propext`, `Classical.choice` and `Quot.sound`. Comparator confirmed that the four [proofs](Lean/Solution.lean) establish exactly the statements in [Challenge.lean](Lean/Challenge.lean). The proofs use no `sorry` and are independent of that file.

Judging whether the Lean statements capture the paper’s claims requires mathematical review. The [proof guide](docs/Scope.md) and [comparison notes](docs/ERRATA-AND-DEVIATIONS.md) explain the definitions and where the proofs take different routes.

## Reproduce the checks

With Git, Bash, Python 3.11 or newer and elan installed, run these commands from the repository root.

```sh
python3 scripts/cache.py
bash scripts/build.sh
python3 scripts/dependencies.py
python3 scripts/check_index.py
```

See the [verification guide](DESIGN.md#local-verification) for kernel replay, axiom checks and the separate Comparator run.

## License

The software is licensed under [Apache 2.0](LICENSE). See the [notices](NOTICE), [third-party terms](THIRD_PARTY_NOTICES.md) and [workflow credits](docs/ERRATA-AND-DEVIATIONS.md#workflow-credit).

## Authors

Vahagn Nersesyan, NYU-ECNU Institute of Mathematical Sciences at NYU Shanghai.

Manuel Rissel, Institute of Mathematical Sciences, ShanghaiTech University.
