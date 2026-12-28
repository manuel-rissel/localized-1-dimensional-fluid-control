"""Check proof dependencies within SingleControl and across the supporting libraries."""

import re
import tomllib

HEADER = """import SingleControl
import Lean.Util.CollectAxioms

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
"""
WALK = """  let mut count : Nat := 0
  for (root, required) in checks do
    let stop := count + required.length
    let mut todo : Array (Name × List Name) := #[(root, [])]
    let mut seen : NameSet := {}
    let mut i := 0
    while i < todo.size do
      let (n, prev) := todo[i]!
      i := i + 1
      if seen.contains n then continue
      seen := seen.insert n
      if required.contains n then
        count := count + 1
        let trail := (n :: prev).reverse.map fun x => x.toString
        logInfo ("PATH " ++ String.intercalate " -> " trail)
        if count == stop then break
      let some j := env.getModuleIdxFor? n | continue
      let mod := env.header.modules[j.toNat]!.module
      unless mod.getRoot == `SingleControl do continue
      let some info := env.find? n | continue
      let some body := info.value? (allowOpaque := true) | continue
      for d in body.getUsedConstants do
        if !seen.contains d then
          todo := todo.push (d, n :: prev)
    for n in required do
      unless seen.contains n do
        throwError m!"MISSING {root} -> {n}"
  logInfo m!"PATHS CHECKED {count}"
"""


def verify_paths(read, run_lean):
    verify_group(read("docs/proof-routes.txt"), run_lean, "Routes", WALK)
    libs = sorted(lib["name"] for lib in tomllib.loads(read("lakefile.toml"))["lean_lib"])
    if not libs or not all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", lib) for lib in libs):
        raise SystemExit("Check local library names")
    names = ", ".join("`" + lib for lib in libs)
    match = "unless mod.getRoot == `SingleControl do continue"
    if WALK.count(match) != 1:
        raise SystemExit("Missing traversal boundary")
    walk = WALK.replace(match, f"unless (#[{names}] : Array Name).contains mod.getRoot do continue")
    verify_group(read("docs/library-routes.txt"), run_lean, "LibraryRoutes", walk)


def verify_group(lines, run_lean, stem, walk):
    paths = {}
    for row in lines.splitlines():
        if not row.strip():
            continue
        root, target = row.split()
        for name in (root, target):
            if not re.fullmatch(r"(?:SingleControl|Planar)\.[\w.']+", name):
                raise SystemExit(f"Invalid name in proof routes: {name}")
        paths.setdefault(root, []).append(target)
    if not paths:
        raise SystemExit("No proof routes")
    checks = ",\n".join(
        f"    (``{root}, [" + ", ".join("``" + target for target in targets) + "])"
        for root, targets in paths.items()
    )
    source = HEADER + "  let checks : List (Name × List Name) := [\n" + checks + "]\n" + walk
    result = run_lean(stem, source)
    count = sum(map(len, paths.values()))
    if f"PATHS CHECKED {count}" not in result.splitlines():
        raise SystemExit("Incomplete proof dependency check")
    print(f"{stem} verified {count} proof paths from {len(paths)} theorem statements.")
