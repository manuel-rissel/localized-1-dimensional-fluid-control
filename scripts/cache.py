#!/usr/bin/env python3
# Supports both selected imports and the root Mathlib module.
"""Fetch only the Mathlib modules imported by the project and their dependencies."""
from pathlib import Path
import re
import subprocess
import sys
from check_sources import code_only

project = Path(__file__).resolve().parents[1]
imports = set()
for directory in [project, *(d for d in project.iterdir() if d.is_dir() and d.name not in {".lake", ".git"})]:
  for source in (directory.glob("*.lean") if directory == project else directory.rglob("*.lean")):
    if any(x in source.parts for x in (".lake", ".git")):
        continue
    text = code_only(source.read_text(encoding="utf-8"))
    imports.update(re.findall(r"^\s*(?:public\s+)?import\s+(?:all\s+)?(Mathlib(?:\.[^\s]+)?)\s*$", text, re.M))
if "Mathlib" in imports:
    imports = {"Mathlib"}
if not imports:
    raise SystemExit("No Mathlib imports found.")
if sys.argv[1:] == ["--list"]:
    print(*sorted(imports), sep="\n")
else:
    subprocess.run(["lake", "exe", "cache", "get", *([] if "Mathlib" in imports else sorted(imports))], check=True, cwd=project)
