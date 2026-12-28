# Reading the formal statements

Start with the [opening theorem](Lean/Challenge.lean#L376). First read the order of the quantifiers. The disk and its field are fixed before the fluid data. Both alternatives use the very same time slices of the prescribed force. Their coefficients occur inside different existential quantifiers. At the end of each alternative, `Reaches` imposes the norm estimate and **all** observation identities on a single velocity.

## Two independent module roots

All Lean sources are in [Lean/](Lean/). Run Lake from the repository root. The [Lake configuration](lakefile.toml) sets the source directory, so imports use the module names below.

| Import | What it contains |
|---|---|
| [`Challenge`](Lean/Challenge.lean) | Mathlib definitions, explicit mathematical data and four comparison statements. Each compared statement has its own docstring and an intentional `sorry`. |
| [`ControlData`](Lean/ControlData.lean) | Definitions with proofs of well-definedness for the four control results and the other results in the library. |
| [`Solution`](Lean/Solution.lean) | Proofs with the same four fully qualified names as in `Challenge`, plus seven further results using `ControlData` and the proof library. |
| [`SingleControl`](Lean/SingleControl.lean) | The solution and the complete library of supporting results. This is the default build target. |

Load either the statement root or the proof root in a Lean session. The two environments share the names of the four control results. [The source check](scripts/check_comparison.py) removes the statement stubs and compares all the shared definitions and their documentation in order. Only `ControlData` needs the extra reflection import and two blocks of definitions for further results. It checks the theorem headers and the [list of names](comparator.json). The actual comparison of elaborated terms belongs to Comparator. There are no unspecified definitions.

## How the proofs are organised

The modules under [`Lean/SingleControl/Theorems`](Lean/SingleControl/Theorems/) prove the numbered results in the paper. [`Lean/Solution.lean`](Lean/Solution.lean) connects them to the four statements in [`Lean/Challenge.lean`](Lean/Challenge.lean).

[`FlowAnalysis`](Lean/FlowAnalysis/) supplies the analytic estimates. [`ControlFoundations`](Lean/ControlFoundations/) contains the energy and pressure formulations, the finite-dimensional correction argument and auxiliary constructions for prescribed families of forces. [`ScalarForcing`](Lean/ScalarForcing/) specialises the forcing to a fixed field with one scalar amplitude.

For example, the [time interval argument](Lean/Planar/Periodic/LowOrder.lean#L81) joins a free evolution to a controlled one. It applies a lemma for a pair of coefficients to $(\alpha,0)$. The [reduction](Lean/ScalarForcing/Reduction.lean#L119) gives exactly the force $F(t)+\alpha(t)W$. The [periodic theorem](Lean/Solution.lean#L895) quantifies over just one scalar function.

## Reading the control laws in the paper

The [main theorem](manuscript/One_Profile_Control.pdf#page=2) and the three theorems of Section 2 use a scalar function on $[0,T]$. Lean uses a smooth function on the real line supported in $(b,T)$. Restriction gives the physical control. Conversely, compact support in the open window permits smooth extension by zero. Take $b=0$ for the full window. The symbol `ω₀` names the paper's interior control region $\omega$.

In (1.4), the nonnegative densities $f,g$ on $\Gamma$ are positive precisely on $I,O$. Their supports lie in the two closed arcs contained in $\Gamma$. They therefore vanish near the relative boundary of $\Gamma$ in $\partial\Omega$, so extending them by zero gives the smooth functions on the entire wall used in [Section 2.2](manuscript/One_Profile_Control.pdf#page=6). In `Densities`, `p.u` and `p.v` give the arclength representatives. The normal signal is $\alpha(t)(g-f)$ and the curl signal is $\alpha(t)f$.

The bounded-domain main statement and Theorem 2.1 use the space-time force directly. Theorem 2.2 uses the equivalent time-indexed family of spatial $L^2$ fields. The [force identification](Lean/SingleControl/ForceFubini.lean) works in both directions. The statement `Slices` records almost-everywhere agreement and equality of the norms.

## From the bounded statements to the library

Here `Theorems` abbreviates the namespace `SingleControl.Theorems`. These tables include the additional library results described in the [theorem guide](docs/Results.md#other-results-in-the-proof-library). Each row identifies the direction of the proof where an equivalence is unnecessary. Most conversion lemmas are private to [`Solution`](Lean/Solution.lean). The periodic embedding, extension and associated observation results are also available to library users.

| Object in `PlanarControl.Bounded` | Library formulation | Where the identification is made |
|---|---|---|
| `SmoothDomain` and `Accessible` | `Interior.SmoothDomain` and `LocalizedBoundary.Domain` | [`SmoothDomain.original`](Lean/Solution.lean#L34) and `SmoothDomain.access` repackage the defining function and relative openness. |
| `Arcs` and `Densities` | `Planar.ArcControl.Arcs` and `Densities` | [`Arcs.original`](Lean/Solution.lean#L41) and its reverse preserve the oriented unit-speed intervals. The two unit-mass functions are unchanged. |
| `Solenoidal`, `H1`, `V` and `CurlOf` | The weak tangent space, its derivative graph and the bounded curl inverse | [`interior_goal`](Lean/Solution.lean#L99) uses `Interior.orthogonal_iff`. [`curl_inversion`](Lean/Solution.lean#L179) applies `Planar.WallData.lemma_3_1_tangent`. |
| `Profile`, `formula` and `Slices` | `Planar.Profile.W` and the iterated forcing representative | [`profile_field`](Lean/Solution.lean#L71) uses the [indicator identities](Lean/SingleControl/IndicatorLaw.lean). [`interior_control`](Lean/Solution.lean#L126) applies `ForceFubini.of_cylinder`. |
| `Signals` and `Flow` | `Wall.Motion` and `Planar.Interior.InteriorFlow` | [`Flow.motion`](Lean/Solution.lean#L52), `Flow.ofMotion`, `Flow.interior` and `Flow.ofInterior` retain the energy, momentum and trace identities. |
| `WithPressure` and `Reaches` | Physical pressure recovery and uniqueness | [`interior_goal`](Lean/Solution.lean#L99) uses `Theorems.interior_physical` and [`interior_unique`](Lean/Solution.lean#L91). [`steers_of_matching`](Lean/Solution.lean#L113) recovers the wall assertions. |
| `Pulse`, `Small` and `Volumes` | Support, displacement and arc flux | [`steers_of_matching`](Lean/Solution.lean#L113) applies `Theorems.volumes` to the same amplitude that attains the terminal state. |
| `Observation`, `meanVelocity` and `readings` | Local submersions, finite linear maps and [regional measurements](Lean/SingleControl/RegionMeans.lean) | [`Observation.reduce`](Lean/Solution.lean#L81) reduces a linear map to its range. [`regional_observations`](Lean/Solution.lean#L608) checks smoothness and each individual mean. |
| `NoReflection`, `Uniform`, `Steers` and `FromRest` | [`Theorems.theorem_7_1`](Lean/SingleControl/Theorems/Reflection.lean) | [`reflection_criterion`](Lean/Solution.lean#L456) passes the explicit overlap to the library. The projection at rest uses the field of constant curl one. |
| `Saturation.Harmonic`, `Trace` and `Endpoint` | Harmonic lifting and the integrated tangential equation | [`endpoint_iff`](Lean/Solution.lean#L343) uses uniqueness of the trace operator and identifies the momentum integrands. The normal identity concerns the full velocity. |
| `Saturation.Available` and `LocalSaturation` | `Reflection.AvailableList` and `Reflection.LocalSaturation` | [`available_iff`](Lean/Solution.lean#L411) and [`localSaturation_iff`](Lean/Solution.lean#L439) preserve one family for all fluid parameters and the common error bounds. |
| `moment`, `InletSignal` and `densityTopology` | The inlet test and relative topology on normalized densities | [`integral_criterion`](Lean/Solution.lean#L472) and [`densityHomeomorph`](Lean/Solution.lean#L484) transfer the sufficient and generic conditions. |
| `Allowed`, `combinedWall` and `Combined` | `Theorems.Combined` and `Theorems.corollary_7_4` | [`combined_of_original`](Lean/Solution.lean#L561) preserves the physical traces. [`fixed_combination`](Lean/Solution.lean#L584) uses both exceptional-set statements. |

In the independent-input comparison the tangential part is `U` and the normal lift is $\alpha Y$. Their sum is the physical velocity. The lift vanishes at both endpoints because the input has compact support in the open time interval. The available list is tested against this variational endpoint. The one-input approximant must be a physical `Flow`. This distinction matters when reading Theorem 7.1(ii).

## From the periodic statements to the library

| Object in `PlanarControl.Flat` | Library formulation | Where the identification is made |
|---|---|---|
| `Velocity`, `V`, `MemHs` and `hsNorm` | `Planar.Periodic.V r` with normalized Fourier norm | [`embed`](Lean/Solution.lean#L686), `mem_iff` and [`norm_embed`](Lean/Solution.lean#L696) identify the fields and the precise area factor. |
| `OpenIn`, `RegularObservation` and `BoundedLinear` | Relative open sets and derivatives on the normed Sobolev space | [`observation_on_V`](Lean/Solution.lean#L730) restricts to that space. [`observation_admissible`](Lean/Solution.lean#L869) gives the reverse passage. Values away from the Sobolev space are immaterial. |
| `Energy` and `Pressure` | `ControlFoundations.Registry.Solution` and `ControlFoundations.MomentumPressure.FullMomentum` | [`energy_iff`](Lean/Solution.lean#L637) and [`pressure_iff`](Lean/Solution.lean#L645) retain the physical derivatives and rescale the pressure test coordinates. |
| `Regular` and `Solves` | `SingleControl.Periodic.StrongSolution` | [`solves_of_strong`](Lean/Solution.lean#L677) gives the delayed Sobolev regularity, energy solution and normalized pressure. |
| `Chart`, `Formula` and `vortices` | `PeriodicExtra.rotated_profile`, `Theorems.theorem_2_3` and the linear range reduction | [`periodic_control`](Lean/Solution.lean#L883) applies the same orthogonal frame to positions and velocities and checks the zero extension. |
| `FourierModes` | Physical sine and cosine fields and [`Theorems.corollary_6_4_symmetric`](Lean/SingleControl/Theorems/FourierCriterion.lean) | [`fourier_profiles`](Lean/Solution.lean#L935) and `profiles_unique` identify the field. [`fourier_control`](Lean/Solution.lean#L1022) proves both directions, with independent temporal coefficients. |

## Local verification

The [build commands](README.md#reproduce-the-checks) use Lean `4.35.0-rc2` and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The [manifest](lake-manifest.json) pins the dependencies. The figures cover the complete proof library, including its supporting analysis.

| Check | Local result |
|---|---|
| Lean kernel | A fresh replay accepted all 4,729 modules in the proof library. |
| Axioms | The [audit](scripts/audit.py) checked 67,660 declarations, including private ones, and ran `#print axioms` on all 42,265 exports. Only `propext`, `Classical.choice` and `Quot.sound` were permitted. |
| Statement comparison | Comparator accepted all four main theorems against their independent statements. The local macOS comparison ran without the Linux sandbox. |
| Independent kernels | Both con-ron and NanoDa accepted the solution export. |

### Reproducing the audit

The cache script downloads the required Mathlib modules. The build script checks the sources, builds the proof library in stages, builds `Challenge` separately and audits the proofs. The two final Python commands construct the dependency graph and check the documentation against it. For the proof library alone, run `lake build`. To use the library, import `SingleControl`.

[Build and verify](.github/workflows/check.yml) runs on pushes and pull requests to `main`. It checks the source inventory and metadata, builds the library and the separate challenge, audits axioms, checks the dependency graph and manuscript index, and replays the library in a fresh Lean kernel. The hosted jobs split compilation into two stages. To repeat the kernel replay locally, run the following command after building.

```sh
lake env leanchecker --verbose --fresh SingleControl
```

After a successful build on `main`, [Comparators](.github/workflows/comparators.yml) restores the compiled modules for that commit. It runs `lake comparator` in a Linux sandbox to compare all four main results and check their proofs with Lean, con-ron and NanoDa. The workflow adds the independent checkers to a temporary copy of [the configuration](comparator.json). It uses the [con-ron revision selected for this toolchain](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/checker-revisions.json). The two README badges link to the corresponding runs. The [Palomar preflight](#checking-a-candidate-for-palomar) remains a separate manual step.

### Inspecting the four theorems and their axioms

After building the project, put these commands in a file outside the project and run `lake env lean /path/to/Inspect.lean`.

```lean
import SingleControl
#check PlanarControl.Bounded.localized_control
#check PlanarControl.Bounded.interior_control
#check PlanarControl.Bounded.boundary_control
#check PlanarControl.Flat.periodic_control
#print PlanarControl.Bounded.Flow
#print PlanarControl.Flat.Solves
#print axioms PlanarControl.Bounded.localized_control
#print axioms PlanarControl.Bounded.interior_control
#print axioms PlanarControl.Bounded.boundary_control
#print axioms PlanarControl.Flat.periodic_control
```

## Verification outputs

The [reproduction commands](README.md#reproduce-the-checks) create the following local files in `.lake/build/verification/`.

| File | How to use it |
|---|---|
| `published.log` and `libraries.log` | Find a declaration's `#print axioms` result and the audit of all declarations in the proof modules. |
| `listexports.log` | Identify the public constants checked individually. [`entrypoints.txt`](docs/entrypoints.txt) lists the selected results that must be theorems. |
| `routes.log` and `libraryroutes.log` | Trace checked proof paths required by [the single-profile list](docs/proof-routes.txt) and [the library list](docs/library-routes.txt). |
| `modules.jsonl.gz` | Read direct imports and source digests. |
| `declarations.jsonl.gz` | Follow references from types and proof terms. External constants are leaves. |
| `order.txt` and `closures.tsv` | Inspect a dependency order and sizes of transitive closures. |

[The worked example](docs/Scope.md#which-results-does-a-proof-use) distinguishes the wall theorem's actual proof dependencies from separately proved transport results.

## Checking a candidate for Palomar

1. Confirm that the [metadata](formalization.yaml) names the authors and responsible maintainer for this revision. Check the paper citation against the [source rules](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#33-mathematical-sources-and-related-formalisations).
2. Run `python3 scripts/check_submission.py` to guard against unfilled variables. This local check is deliberately narrow. Reviewers must still confirm names and permissions.
3. On a Linux host with the supported sandbox and toolchain, a local `lake comparator --config comparator.json` can check the configuration. The [hosted preflight](.github/workflows/palomar.yml) runs the [pinned registry workflow](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/.github/workflows/submission.yml) with additional checks.
4. After the intended revision is on GitHub, choose **Actions → Palomar mechanical preflight → Run workflow** on that revision. The person running it must choose their true relationship to the formalization. Confirm the report identifies the intended commit and configuration. Resolve any failure before relying on it.
5. Submission, registration and publication are separate human decisions. The workflow performs a mechanical check only. A later edit to the source or metadata changes the commit and calls for another preflight.

The project lives at the repository root. The metadata path is `formalization.yaml` and the single configuration is `comparator.json`. The [registry instructions](https://submit.palomar-registry.org/llms.txt) and [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) govern the hosted process.

## Citation and sources

When citing the Lean formalization, include the [authors](README.md#authors), [paper title](manuscript/One_Profile_Control.pdf) and exact Git commit. The [project metadata](formalization.yaml) records the source, maintainer, use of AI and review status. Separate AI reviewers compared the statements with the manuscript. The project makes no claim of human certification or registry acceptance. Novelty and priority have not been assessed.

The [source inventory](docs/sources.sha256) gives a SHA-256 digest for each Lean file. The library incorporates elliptic regularity from PDEAtlas and a proof of Brouwer’s fixed point theorem. See the [notices](NOTICE), [third-party terms](THIRD_PARTY_NOTICES.md) and [workflow credits](docs/ERRATA-AND-DEVIATIONS.md#workflow-credit).
