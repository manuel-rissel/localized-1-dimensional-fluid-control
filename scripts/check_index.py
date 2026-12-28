#!/usr/bin/env python3
"""Compare the two public proof guides with the audited Lean declarations."""
import gzip
import hashlib
import json
import re
from collections import Counter
from functools import cache
from pathlib import Path

from audit import LOGS, ROOT, check, read
from source_paths import source_file

INDEX = {"Manuscript.md": 48, "Supporting.md": 103}
REFERENCE = re.compile(r"\[\x60([^\x60]+)\x60\]\(\.\./([^()#]+\.lean)#L(\d+)\)")
STATUS = {"Proved", "Alternative proof", "Definition", "Overview", "Implication"}


def records(name):
    path = LOGS / f"{name}.jsonl.gz"
    check(path.is_file(), "Run python3 scripts/dependencies.py first.")
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        for line in stream:
            yield json.loads(line)


@cache
def source(path, digest):
    content = (ROOT / path).read_bytes()
    check(hashlib.sha256(content).hexdigest() == digest, f"Source changed since audit: {path}")
    return content.decode("utf-8").splitlines()


def check_links():
    pages = [ROOT / "README.md", ROOT / "DESIGN.md", *sorted((ROOT / "docs").glob("*.md"))]
    count = 0
    for page in pages:
        content = page.read_text(encoding="utf-8")
        for link in re.findall(r"\]\(([^ )\n]+)\)", content):
            if link.startswith(("https://", "http://")):
                continue
            path, _, anchor = link.partition("#")
            target = (page.parent / path).resolve() if path else page
            check(target.is_relative_to(ROOT) and target.exists(), f"{page.name}: {link}")
            if anchor.startswith("L") and anchor[1:].isdigit():
                check(1 <= int(anchor[1:]) <= len(target.read_bytes().splitlines()),
                      f"{page.name}: out of range: {link}")
            elif anchor and target.suffix == ".md":
                # Internal links use plain headings with GitHub's lowercase slugs.
                headings = re.findall(r"^#{1,6} +(.+)$", target.read_text(encoding="utf-8"), re.M)
                slugs = {re.sub(r"[^\w -]", "", h.lower()).strip().replace(" ", "-")
                         for h in headings}
                check(anchor in slugs, f"{page.name}: unknown heading: {link}")
            count += 1
    print(f"Checked {count} local documentation links.")


def check_comparison_links():
    """Keep each table row on the same theorem in both independent modules."""
    expected = set(json.loads(read("comparator.json"))["theorem_names"])
    sources = {name: read(source_file(name)).splitlines() for name in ("Challenge", "Solution")}
    statement_url = source_file("Challenge").as_posix()
    proof_url = source_file("Solution").as_posix()
    found = set()
    for row in read("README.md").splitlines():
        if not row.startswith("| ") or f"]({statement_url}#L" not in row:
            continue
        challenge = re.search(rf"\]\({re.escape(statement_url)}#L(\d+)\)", row)
        proof = re.search(rf"\[`([\w.]+)`\]\({re.escape(proof_url)}#L(\d+)\)", row)
        check(challenge and proof, "Each comparison row requires a statement and proof link")
        full = "PlanarControl." + proof[1]
        check(full in expected and full not in found, f"Unexpected comparison name {full}")
        found.add(full)
        for module, line in (("Challenge", challenge[1]), ("Solution", proof[2])):
            text = sources[module]
            n = int(line) - 1
            prefix, name = full.rsplit(".", 1)
            namespaces = [s for s in text[:n] if s.startswith("namespace PlanarControl.")]
            check(namespaces and namespaces[-1] == "namespace " + prefix and
                  text[n].startswith("theorem " + name + " "),
                  f"Incorrect {module}.lean link for {full}")
    check(found == expected, f"Missing comparisons in README {sorted(expected - found)}")
    print(f"Checked statement and proof destinations for {len(found)} comparison rows.")


def main():
    check_links()
    check_comparison_links()
    modules = {m["name"]: m for m in records("modules")}
    for m in modules.values():
        path = ROOT / m["file"]
        check(hashlib.sha256(path.read_bytes()).hexdigest() == m["sha256"],
              f"Source changed since audit: {path}")
    exports = {s.split(" ", 1)[1] for s in (LOGS / "listexports.log").read_text(
        encoding="utf-8").splitlines() if s.startswith(("THEOREM ", "CONSTANT "))}
    origins = {d["name"]: d["module"] for d in records("declarations") if d["name"] in exports}
    seen = set()
    total = 0
    for guide, expected in INDEX.items():
        counts = Counter()
        for line_number, row in enumerate(read(Path("docs") / guide).splitlines(), 1):
            if not row.startswith("| ") or row.startswith(("| Argument |", "| Result |")):
                continue
            loc = f"{guide} line {line_number}"
            columns = row.split("|")
            check(len(columns) == 5, f"Invalid table row at {loc}")
            label = columns[2].strip().split("<br>", 1)[0].strip("*")
            check(label in STATUS, f"Unknown status at {loc}: {label}")
            counts[label] += 1
            refs = REFERENCE.findall(columns[3])
            check(refs and len(refs) == columns[3].count(".lean"), f"Missing reference at {loc}")
            for printed, path, line in refs:
                name = "SingleControl." + printed
                if name not in origins:
                    name = printed
                check(name in origins, f"Unverified declaration at {loc}: {printed}")
                m = modules[origins[name]]
                check(m["file"] == path, f"Wrong file for {name} at {loc}")
                text = source(path, m["sha256"])[int(line) - 1]
                tail = re.escape(name.rsplit(".", 1)[-1])
                check(re.search(r"\b(?:theorem|lemma|abbrev|def|structure|inductive)\s+"
                                r"(?:[\w.]+\.)?" + tail + r"(?=\s|$|[:({])", text),
                      f"Wrong source line for {name} at {loc}")
                seen.add(name)
                total += 1
        check(sum(counts.values()) == expected, f"Incorrect number of rows in {guide}")
        print(f"{guide} has {expected} rows. {dict(counts)}")
    print(f"Verified {total} references to {len(seen)} distinct public declarations.")


if __name__ == "__main__":
    main()
