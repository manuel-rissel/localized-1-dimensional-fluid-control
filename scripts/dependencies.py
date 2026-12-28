#!/usr/bin/env python3
"""Extract every local type and proof dependency from a built umbrella module."""
import gzip
import hashlib
import json
from graphlib import TopologicalSorter

from source_paths import source_file
from audit import ROOT, LOGS, IMPORTS, proof_modules, check, read, run_lean

EXTRACT = r"""
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let roots : Array Name := #[LIBRARY_NAMES]
  let out ← IO.FS.Handle.mk ".lake/build/verification/terms.txt" .write
  for m in env.header.modules, md in env.header.moduleData do
    if roots.contains m.module.getRoot then
      let imports := md.imports.map fun i => i.module.toString
      out.putStrLn ("MOD " ++ (toJson (m.module.toString, imports)).compress)
  env.constants.forM fun n c => do
    let some i := env.getModuleIdxFor? n | return
    let m := env.header.modules[i.toNat]!.module
    unless roots.contains m.getRoot do return
    let ty := c.type.getUsedConstants.map Name.toString
    let val := c.value? (allowOpaque := true)
    let used := (val.map Expr.getUsedConstants).getD #[]
    let kind := if getOriginalConstKind? env n == some .thm then "theorem" else "other"
    let row := #[toJson n.toString, toJson m.toString, toJson kind, toJson ty,
      toJson (used.map Name.toString), toJson (toString (hash c.type)),
      toJson (val.map fun v => toString (hash v))]
    out.putStrLn ("DECL " ++ (toJson row).compress)
"""


def write_gzip(path, records):
    with path.open("wb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as f:
        for record in records:
            f.write((json.dumps(record, sort_keys=True, ensure_ascii=False, separators=(",", ":")) + "\n").encode())


def closure(start, graph):
    seen = set()
    todo = [start]
    while todo:
        node = todo.pop()
        if node in seen or node not in graph:
            continue
        seen.add(node)
        todo.extend(graph[node])
    return seen


def main():
    LOGS.mkdir(parents=True, exist_ok=True)
    expected, libs = proof_modules()
    roots = ", ".join("`" + n for n in libs)
    run_lean("Terms", IMPORTS + EXTRACT.replace("LIBRARY_NAMES", roots))
    modules = {}
    decls = {}
    with (LOGS / "terms.txt").open(encoding="utf-8") as output:
        for line in output:
            if line.startswith("MOD "):
                m, imports = json.loads(line[4:])
                fn = ROOT / source_file(m)
                modules[m] = {"file": fn.relative_to(ROOT).as_posix(), "imports": sorted(imports),
                              "sha256": hashlib.sha256(fn.read_bytes()).hexdigest()}
            elif line.startswith("DECL "):
                name, m, kind, types, values, thash, vhash = json.loads(line[5:])
                check(name not in decls, name)
                decls[name] = {"module": m, "kind": kind, "type": sorted(set(types)),
                               "value": sorted(set(values)), "typeHash": thash, "valueHash": vhash}
    check(modules.keys() == expected, "Missing modules " + str(expected ^ modules.keys()))
    graph = {k: set(v["imports"]) & expected for k, v in modules.items()}
    order = list(TopologicalSorter(graph).static_order())
    check(set(order) == closure("SingleControl", graph) == expected, "Inaccessible modules")
    values = {k: v["value"] for k, v in decls.items()}
    terms = {k: set(v["type"] + v["value"]) for k, v in decls.items()}
    # Preserve generated self-references in the export. Only disregard
    # compiler-generated implementations when ordering declarations.
    local = {k: {n for n in deps if n in decls} for k, deps in terms.items()}
    recursive = {k for k, v in local.items() if k in v}
    check(all(k.endswith("._unsafe_rec") and decls[k]["kind"] != "theorem"
              for k in recursive), "Unexpected recursion")
    order = list(TopologicalSorter({k: v - {k} for k, v in local.items()}).static_order())
    check(set(order) == decls.keys(), "Declaration dependency cycle")
    (LOGS / "order.txt").write_text("\n".join(order) + "\n", encoding="utf-8")
    for n, row in decls.items():
        check(row["kind"] != "theorem" or row["valueHash"] is not None, "No proof for " + n)
    check(all(d in modules for d in (v["module"] for v in decls.values())), "Orphan declaration")
    write_gzip(LOGS / "declarations.jsonl.gz", (dict(name=k, **decls[k]) for k in sorted(decls)))
    write_gzip(LOGS / "modules.jsonl.gz", (dict(name=k, **modules[k]) for k in sorted(modules)))
    summary = ["name\tmodule\tlocal_body_closure\tlocal_type_and_body_closure"]
    for name in sorted(set(read("docs/entrypoints.txt").split())):
        check(name in decls and decls[name]["kind"] == "theorem", name)
        summary.append(f"{name}\t{decls[name]['module']}\t{len(closure(name, values))}\t{len(closure(name, terms))}")
    (LOGS / "closures.tsv").write_text("\n".join(summary) + "\n", encoding="utf-8")
    print(f"{len(modules)} modules, {len(decls)} declarations, "
          f"{sum(len(t) for t in terms.values())} distinct direct references, "
          f"{sum(len(t & decls.keys()) for t in terms.values())} local references.")


if __name__ == "__main__":
    main()
