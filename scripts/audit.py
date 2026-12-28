#!/usr/bin/env python3
"""Audit the axioms of every declaration and check each exported name individually."""
import re
import subprocess
import tomllib
from routes import verify_paths
from source_paths import ROOT, SOURCE_DIR

LEAN = ROOT / SOURCE_DIR
LOGS = ROOT / ".lake/build/verification"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def check(ok, detail):
    if not ok:
        raise SystemExit(detail)


def proof_modules():
    libs = {lib["name"] for lib in tomllib.loads(read("lakefile.toml"))["lean_lib"]}
    check({"Challenge", "Solution", "ControlData"} <= libs,
          "Missing Palomar modules in lakefile.toml")
    # Only the statement module has intentional holes. FULL_AUDIT checks
    # that it is absent from the actual proof closure.
    libs.remove("Challenge")
    result = set()
    for root in libs:
        if (LEAN / f"{root}.lean").is_file():
            result.add(root)
        for path in (LEAN / root).rglob("*.lean"):
            result.add(".".join(path.relative_to(LEAN).with_suffix("").parts))
    return result, sorted(libs)


IMPORTS = "import SingleControl\nimport Lean.Util.CollectAxioms\n"
FULL_AUDIT = """
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  if ← MonadLog.hasErrors then
    throwError "Errors before running the audit"
  let env ← getEnv
  let roots : Array Name := #[LIBRARY_NAMES]
  for m in env.header.modules do
    if roots.contains m.module.getRoot then logInfo m!"IMPORT {m.module}"
    if m.module.getRoot == `Challenge then throwError "Challenge is an import"
  let localNames ← env.constants.foldM (init := (#[] : Array Name)) fun names n _ => do
    match env.getModuleIdxFor? n with
    | some idx =>
      if roots.contains (env.header.modules[idx.toNat]!.module.getRoot) then
        return names.push n
      return names
    | none => return names
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  let mut numThm : Nat := 0
  for n in localNames do
    if getOriginalConstKind? env n == some .thm then numThm := numThm + 1
    for a in (← collectAxioms n) do
      unless allowed.contains a do
        throwError "Unexpected axiom {a} in {n}"
      seen := seen.insert a
  if localNames.isEmpty || (← MonadLog.hasErrors) then throwError "Check imports"
  logInfo m!"AXIOM UNION: {seen.toArray}"
  logInfo m!"AUDIT PASSED: {localNames.size} imported local declarations including {numThm} theorems."
"""


def run_lean(stem, contents):
    audit = LOGS / f"{stem}.lean"
    log = LOGS / (stem.lower() + ".log")
    audit.write_text(contents, encoding="utf-8")
    with log.open("w", encoding="utf-8") as out:
        proc = subprocess.run(["lake", "env", "lean", "-j2", "-s65536", str(audit)],
                              stdout=out, stderr=subprocess.STDOUT, cwd=ROOT)
    output = log.read_text(encoding="utf-8")
    diagnostics = [line for line in output.splitlines() if re.search(r"(warning|error):", line)]
    if diagnostics or proc.returncode:
        print("\n".join(diagnostics[:20] or output.splitlines()[-20:]))
        raise SystemExit(f"Lean diagnostics in {log}")
    return output


def check_public(names):
    """Check the complete list while limiting the lifetime of Lean's command state."""
    size = 4096
    ordered = sorted(names)
    logs = []
    for start in range(0, len(ordered), size):
        batch = ordered[start:start + size]
        commands = "".join(f"#print axioms {name}\n" for name in batch)
        source = "module\n" + IMPORTS + "\nset_option linter.auxLemma false\n" + commands
        output = run_lean(f"Published{start // size + 1:02}", source)
        checks = re.findall(
            r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
            output, re.M
        )
        seen = set()
        for name, deps in checks:
            unknown = set(filter(None, re.split(r"[,\s]+", deps))) - ALLOWED
            check(not unknown, f"Unexpected axioms for {name}: {sorted(unknown)}")
            check(name not in seen, f"Duplicate axiom output for {name}")
            seen.add(name)
        expected = set(batch)
        check(seen == expected, f"Axiom output mismatch: {sorted(seen ^ expected)}")
        logs.append(output)
        print(f"Checked {start + len(batch)} of {len(ordered)} exported declarations.", flush=True)
    (LOGS / "published.log").write_text("".join(logs), encoding="utf-8")


ENUMERATE = """
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting true
  let roots : Array Name := #[LIBRARY_NAMES]
  let localNames ← env.constants.foldM (init := (#[] : Array Name)) fun names n _ => do
    match env.getModuleIdxFor? n with
    | some idx =>
      if roots.contains (env.header.modules[idx.toNat]!.module.getRoot) &&
          !n.isInternalOrNum && (env.find? n).isSome then
        return names.push n
      return names
    | none => return names
  for n in localNames do
    if getOriginalConstKind? env n == some .thm then
      logInfo m!"THEOREM {n}"
    else
      logInfo m!"CONSTANT {n}"
  logInfo m!"EXPORTED {localNames.size}"
"""

def main():
    expected, libs = proof_modules()
    LOGS.mkdir(parents=True, exist_ok=True)
    roots = ", ".join("`" + name for name in libs)
    listing = run_lean("ListExports", "module\npublic import SingleControl\nimport Lean.Util.CollectAxioms\n" +
                       ENUMERATE.replace("LIBRARY_NAMES", roots))
    entries = re.findall(r"^(THEOREM|CONSTANT) (.+)$", listing, re.M)
    names = {n for k, n in entries}
    total = re.search(r"^EXPORTED (\d+)$", listing, re.M)
    check(total and int(total[1]) == len(entries) == len(names) > 0, "Incomplete public list")
    required = set(read("docs/entrypoints.txt").split())
    theorems = {n for k, n in entries if k == "THEOREM"}
    check(required and required <= theorems,
          f"Missing or non-theorem entry points: {sorted(required - theorems)}")
    check_public(names)
    verify_paths(read, run_lean)
    output = run_lean("Libraries", IMPORTS + FULL_AUDIT.replace("LIBRARY_NAMES", roots))
    imported = set(re.findall(r"^IMPORT (\S+)$", output, re.M))
    check(expected == imported, f"Library module mismatch: {sorted(expected ^ imported)}")
    check("AUDIT PASSED:" in output, "Missing full declaration audit result.")
    for line in output.splitlines():
        if line.startswith(("AXIOM UNION:", "AUDIT PASSED:")):
            print(line)
    print(f"{len(expected)} modules, {len(required)} entry points, {len(names)} separate axiom checks.")


if __name__ == "__main__":
    main()
