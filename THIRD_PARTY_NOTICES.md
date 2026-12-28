# Third-party software and attribution

## Source and license information

The analytic and control libraries include Apache-2.0 material on localized
control of planar Navier–Stokes flows. The modules have been organised by
mathematical topic, with corresponding changes to imports and names.
The [source inventory](docs/sources.sha256) covers every Lean file in this
repository.

The project's own code and tools use [Apache-2.0](LICENSE). The five files in
`Lean/ControlFoundations/Brouwer/` with the extension `.lean` retain their [MIT terms](Lean/ControlFoundations/Brouwer/LICENSE).
Third-party copyright and modification notices remain in the source tree.
See [NOTICE](NOTICE) and [the file-by-file inventory](third_party/files.tsv).
The inventory covers incorporated Lean code and separately identified
adaptations. A module can have more than one credited source. The [license
inventory](third_party/licenses.tsv) links each retained upstream license or
notice to its recorded revision. The file map uses the original port
inventory and source records. Additional upstream digests use file text with
a terminal newline. A blank field indicates that no digest is asserted.

## uda-lab/leray-hopf

Tomoki Uda, [project citation](https://github.com/uda-lab/leray-hopf/blob/main/CITATION.cff). See the [upstream derivative argument](https://github.com/uda-lab/leray-hopf/blob/e704400f2fb2f26b2ee7f4372c3e1ecbbc82f3dc/LerayHopf/Galerkin/DissipativeODE.lean).

The full Apache License 2.0 is in
`third_party/uda_leray_hopf/LICENSE`.

The two-sided derivative-gluing argument in
`Lean/FlowAnalysis/FiniteGalerkinODE.lean` is adapted to within-interval
derivatives and time-dependent forcing. The rest of that module implements
the stated finite-dimensional ODE construction independently.

## Brouwer fixed point theorem

The five modules in `Lean/ControlFoundations/Brouwer/` come from
<https://github.com/harfe/fixed-point-theorems-lean4>, commit
`93a3eed3364281a9dbf9652bb52356a8db65057c`.

Copyright (c) 2026 harfe. The MIT terms are reproduced in
`Lean/ControlFoundations/Brouwer/LICENSE`. Four files have adjusted imports. The file
`convex_homeos.lean` is unchanged. The proof derives Brouwer's
theorem from a cubical Sperner theorem.

## PDEAtlas

Robert Joseph George, Changhe Yang, Peicong Song, Thomas Y. Hou and Anima Anandkumar,
*PDEAtlas: Partial Differential Equations in Lean*. See the original
[citation record](https://github.com/lean-dojo/PDEAtlas/blob/c11d50e04cce483dad4da0d43d70e4bbec6150da/CITATION.cff), [license](third_party/PDEAtlas/LICENSE)
and [notice](third_party/PDEAtlas/NOTICE). Copyright 2026 PDEAtlas Team.

The source in `Lean/PDE/` consists of 387 modules from
[commit c11d50e04cce483dad4da0d43d70e4bbec6150da](https://github.com/lean-dojo/PDEAtlas/tree/c11d50e04cce483dad4da0d43d70e4bbec6150da).
All are covered by Apache-2.0. The 42 modules excepted by the upstream
notice and the upstream root import are excluded. The retained modules
supply the Sobolev extension, weak potential and global Poisson results
and their dependencies. Local edits adapt names, hypotheses and proofs
to the pinned Lean and Mathlib releases. In particular, direct Lean proofs
replace calls to symbolic tactics. The [inventory](third_party/files.tsv)
records the relative path and both SHA-256 hashes for each module. The path
is the same in the original repository. Each modified file carries a notice.

[GalerkinTime](Lean/Boundary/GalerkinTime.lean) separately adapts three lemmas from
[TemporalCompactness.lean](https://github.com/lean-dojo/PDEAtlas/blob/c11d50e04cce483dad4da0d43d70e4bbec6150da/PDE/Analysis/Evolution/Compactness/AubinLions/TemporalCompactness.lean)
at the same revision. Copyright 2026 PDEAtlas Team, Apache-2.0. The
adaptation uses a closed time interval and the pinned Mathlib API. The
file is tracked by the project source manifest. It is outside the count
of complete vendored upstream modules.

[GraphBoundary](Lean/Boundary/GraphBoundary.lean) specializes the PDEAtlas
[`HasContDiffGraphBoundary`](https://github.com/lean-dojo/PDEAtlas/blob/c11d50e04cce483dad4da0d43d70e4bbec6150da/PDE/Spaces/Sobolev/Boundary/Atlas/Geometric/GraphBoundary.lean)
definition to dimension two and differentiability of order two.
Copyright 2026 PDEAtlas Team. See [the license](third_party/PDEAtlas/LICENSE).

## SymLean

The file [Lean/CAS/Notation.lean](Lean/CAS/Notation.lean) is reproduced unchanged from
[SymLean commit e3c3c6e4a711911446f1449986ab59d34fb3d60a](https://github.com/lean-dojo/SymLean/blob/e3c3c6e4a711911446f1449986ab59d34fb3d60a/CAS/Notation.lean).
Copyright 2026 SymLean Team. See the [Apache-2.0 license](third_party/SymLean/LICENSE).
See the [scoped notice](third_party/SymLean/NOTICE). The
[SymLean citation](https://github.com/lean-dojo/SymLean/blob/e3c3c6e4a711911446f1449986ab59d34fb3d60a/CITATION.cff)
credits Robert Joseph George, Changhe Yang, Peicong Song, Thomas Y. Hou and Anima Anandkumar. This file provides the Euclidean space notation used by PDEAtlas. The optional interfaces and website assets are excluded.

## Riemann mapping theorem

[Lean/Boundary/RiemannMap.lean](Lean/Boundary/RiemannMap.lean) adapts Yury Kudryashov's
[Mathlib contribution 33505](https://github.com/leanprover-community/mathlib4/pull/33505)
at revision `d43061d911b1aeae0788591da437a3b115098962`. Copyright 2025 and 2026
Yury Kudryashov. See the [Apache-2.0 license](third_party/mathlib/LICENSE).
The two upstream source files are listed below.

| Source at the recorded revision | SHA-256 |
|---|---|
| [RiemannMapping.lean](https://github.com/leanprover-community/mathlib4/blob/d43061d911b1aeae0788591da437a3b115098962/Mathlib/Analysis/Complex/RiemannMapping.lean) | `335a97ee3cf41c2f56581b80176decde8de8bb60491a342d3b7eec2146aa8caa` |
| [UnitDisc/Shift.lean](https://github.com/leanprover-community/mathlib4/blob/d43061d911b1aeae0788591da437a3b115098962/Mathlib/Analysis/Complex/UnitDisc/Shift.lean) | `5892b5e8a85d532b934f481af0900d564fcb76e08a4b58a3667729e4f0eb448e` |

The port uses the branch and integral results available in our pinned
Mathlib and includes the required disc automorphisms. The last part
applies the theorem to the planar coordinates of this project and proves
holomorphicity of the inverse. The separate Cayley and real-coordinate
calculations connect it to the boundary control problem.

## Mathlib Sobolev inequality

The [global first-order estimate](Lean/PDE/Spaces/Sobolev/Inequalities/Sobolev/FirstOrder/Global.lean) in the PDEAtlas port
credits Mathlib's `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner`.
Its norm-power and Hölder argument uses an explicit endpoint constant.
See [SobolevInequality.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean).
Copyright (c) 2024 Floris van Doorn. All rights reserved.
Authors: Floris van Doorn, Heather Macbeth. [Apache-2.0](third_party/mathlib/LICENSE).
The link identifies the source file. The PDEAtlas comment does not specify
an original Mathlib revision for this adaptation.

## Packaging and checking conventions

[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/2891de4c48955af824969a263d31b25e7a9a1406)
supplied conventions for separating statements and proofs. This edition follows
the [updated template](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6)
with one configuration for all selected statements. The Palomar preflight
remains manual. The template [license](third_party/palomar_template/LICENSE) is Apache-2.0.

## Volterra and heat kernel references

[OpenAI/NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler/tree/f9e8bc5b38b6e212696e8a30e3e91517af887bbd)
is acknowledged for its Volterra and heat kernel arguments in
`Euler/VolterraConvolution.lean`, `Euler/VolterraFixedPoint.lean`,
`Euler/SobolevHeatKernel.lean`, `Euler/SobolevHeatVolterra.lean` and
`Euler/VolterraUniqueness.lean`. These external files are not part of the
distribution. See the [Apache-2.0 license](third_party/OpenAI_NavierStokesAndEuler_APACHE_2_LICENSE.txt).

## Separately obtained dependencies and tools

[lean-toolchain](lean-toolchain) specifies Lean 4. The [lockfile](lake-manifest.json)
records exact Git revisions for Mathlib, plausible, LeanSearchClient, importGraph,
proofwidgets, aesop, Qq, batteries and Cli. Lake retrieves those packages
separately. The Mathlib adaptations listed above are included in source form.

The [build](.github/workflows/check.yml) and [comparison](.github/workflows/comparators.yml)
workflows follow the two-stage verification approach in Scott Armstrong’s
[FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations/tree/963cdb40fa18cdf38e3c0b30d5dfa6d30d15770d).
The checks use Git, elan, Lean, Lake, Python, Ruby, Bash, bubblewrap, con-ron
and NanoDa. The workflows reference `actions/checkout`, `actions/setup-python`,
`actions/cache` and `leanprover/lean-action`.
These tools and actions are obtained separately under their respective licenses.
The software license does not extend to the manuscript or to cited publications.
