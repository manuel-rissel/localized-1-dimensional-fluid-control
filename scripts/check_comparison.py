#!/usr/bin/env python3
"""Source consistency checks for this repository. Comparator checks the actual terms."""
import json
import re
from source_paths import ROOT, source_file

# Deliberately narrow convention for this project. Every compared theorem
# must have its own docstring followed by a two-line proof stub.
STUB = re.compile(
    r"^/--(?:(?!-/).)*?-/\n"
    r"(?P<header>theorem (?P<name>\w+)\b(?:(?!^\S|\bsorry\b).)*? := by)\n  sorry\n",
    re.M | re.S,
)
REGION = re.compile(r"^namespace (PlanarControl\.\w+)$", re.M)
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def require(value, message):
    if not value:
        raise SystemExit(message)


def common_definitions(source, data):
    """Check every shared definition in order, including its body and documentation.

    ControlData supports additional results in Solution. It needs reflection
    and two further blocks, one per namespace. The entire mathematical body
    of the Challenge must match the remaining definitions.
    """
    header = re.compile(r"\Amodule\n(?P<imports>(?:public import Mathlib[.\w]+\n)+)"
                        r"\n/-!(?:(?!-/).)*?-/\n\n", re.S)
    left, right = header.match(source), header.match(data)
    require(left and right, "Unexpected module header or imports")
    reflection = "public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection\n"
    require(right["imports"].count(reflection) == 1 and
            left["imports"] == right["imports"].replace(reflection, ""),
            "Mathlib imports differ beyond the extra reflection dependency")
    shared = data[right.end():]
    for start, stop in [
        ("/-- Curl in physical coordinates, as an L² class. -/", "end PlanarControl.Bounded"),
        ("/-! ## Finite Fourier controls on the torus -/", "end PlanarControl.Flat"),
    ]:
        require(shared.count(start) == shared.count(stop) == 1,
                "Missing or ambiguous boundary of a library-only section")
        i, j = shared.index(start), shared.index(stop)
        require(i < j, "Misplaced library-only section")
        shared = shared[:i] + shared[j:]
    require(source[left.end():] == shared, "The shared mathematical definitions have diverged")


def check_comparison(root):
    def read(filename):
        path = root / filename
        require(path.is_file() and not path.is_symlink(), f"Missing regular file {filename}")
        return path.read_text(encoding="utf-8")

    config = json.loads(read("comparator.json"))
    require(set(config) == {"challenge_module", "solution_module", "theorem_names",
                            "permitted_axioms"}, "Unexpected Comparator fields")
    require(config["challenge_module"] == "Challenge" and
            config["solution_module"] == "Solution", "Unexpected comparison modules")
    require(set(config["permitted_axioms"]) == AXIOMS, "Unexpected axiom list")
    source = read(source_file("Challenge"))
    proof = read(source_file("Solution"))
    size = len((root / source_file("Challenge")).read_bytes())
    lines = len(source.splitlines())
    require(size <= 100 * 1024 and lines <= 1000, "Challenge exceeds the hard limit")
    imports = re.findall(r"^.*?\bimport\s+([^\n]+)$", source, re.M)
    require(imports and all(re.fullmatch(r"Mathlib(?:\.\w+)+", p) for p in imports),
            "Non-Mathlib import in the Challenge")
    require("public import ControlData\n" in proof, "Solution must import the checked definitions")
    names = []
    for stub in STUB.finditer(source):
        regions = REGION.findall(source[:stub.start()])
        require(regions, "Missing project namespace")
        name = regions[-1] + "." + stub["name"]
        names.append(name)
        require(proof.count(stub["header"] + "\n") == 1, f"Check Solution statement for {name}")
    expected = [
        "PlanarControl.Bounded.interior_control",
        "PlanarControl.Bounded.boundary_control",
        "PlanarControl.Bounded.localized_control",
        "PlanarControl.Flat.periodic_control",
    ]
    require(names == config["theorem_names"] == expected,
            f"Comparator targets and Challenge stubs differ: {names}")
    require(len(re.findall(r"\bsorry\b", source)) == len(names), "Unexpected Challenge hole")
    require(set(names) <= set(read("docs/entrypoints.txt").split()), "Unlisted comparison result")
    foundation = re.sub(r"\n{3,}", "\n\n", STUB.sub("", source))
    common_definitions(foundation, read(source_file("ControlData")))
    print(f"Matched {len(names)} statements, {lines} Challenge lines, {size} bytes.")
    if size > 32 * 1024 or lines > 300:
        print("Above the Palomar advisory size. Within both hard limits.")
    return foundation


if __name__ == "__main__":
    check_comparison(ROOT)
