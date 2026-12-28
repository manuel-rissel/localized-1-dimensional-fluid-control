#!/usr/bin/env python3
"""Find shortest local reference paths in the graph exported by dependencies.py."""
import argparse
from collections import deque
from source_paths import source_file

from audit import LOGS, check
from check_index import records


def load_graph(with_types):
    order = LOGS / "order.txt"
    check(order.is_file(), "Run python3 scripts/dependencies.py first.")
    local = set(order.read_text(encoding="utf-8").splitlines())
    graph, modules = {}, {}
    for row in records("declarations"):
        name = row["name"]
        refs = row["value"] + (row["type"] if with_types else [])
        graph[name] = sorted(local.intersection(refs))
        modules[name] = row["module"]
    check(graph.keys() == local, "The graph and order belong to different builds.")
    return graph, modules


def paths(graph, start):
    previous = {start: None}
    queue = deque([start])
    while queue:
        current = queue.popleft()
        for name in graph[current]:
            if name not in previous:
                previous[name] = current
                queue.append(name)
    return previous


def trace(previous, name):
    chain = []
    if name in previous:
        while name is not None:
            chain.append(name)
            name = previous[name]
    return list(reversed(chain))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", help="Fully qualified name of the starting declaration")
    parser.add_argument("targets", nargs="+", help="Fully qualified local names to look for")
    parser.add_argument("--types", action="store_true", help="Also follow references in types")
    parser.add_argument("--require", action="store_true", help="Fail if any path is missing")
    args = parser.parse_args()
    graph, modules = load_graph(args.types)
    for n in [args.source, *args.targets]:
        check(n in graph, f"Unknown local declaration {n}")
    previous = paths(graph, args.source)
    print("Type and body references" if args.types else "Body references only")
    print(f"From {args.source}, {len(previous)} declarations are reachable including the source.")
    missing = []
    for name in args.targets:
        chain = trace(previous, name)
        if not chain:
            print(f"\nNo local path to {name}.")
            missing.append(name)
            continue
        steps = len(chain) - 1
        unit = "step" if steps == 1 else "steps"
        print(f"\n{steps} {unit} to {name}")
        for i, n in enumerate(chain):
            path = source_file(modules[n])
            print(f"{i:3d}  {n}  [{path}]")
    if args.require and missing:
        raise SystemExit("Required paths missing for " + ", ".join(missing))


if __name__ == "__main__":
    main()
