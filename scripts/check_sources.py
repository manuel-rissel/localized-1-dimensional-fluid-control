#!/usr/bin/env python3
"""Proof-source screen. Only the named comparison statements are left open."""
import re

from check_comparison import check_comparison
from source_paths import ROOT, SOURCE_DIR, source_file

CHALLENGE = source_file("Challenge")

def code_only(text):
    """Mask nested block comments, line comments and quoted strings."""
    result = []
    i = 0
    depth = 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                result.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                result.extend("  ")
                i += 2
            else:
                result.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            result.extend("  ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                end = len(text)
            result.extend(" " * (end - i))
            i = end
        elif text[i] == '"':
            result.append(" ")
            i += 1
            while i < len(text):
                c = text[i]
                result.append("\n" if c == "\n" else " ")
                i += 1
                if c == "\\" and i < len(text):
                    result.append(" ")
                    i += 1
                elif c == '"':
                    break
        else:
            result.append(text[i])
            i += 1
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(result)

def main():
    surface = check_comparison(ROOT)
    files = sorted([*ROOT.glob("*.lean"), *(p for d in ROOT.iterdir() if d.is_dir() and d.name not in {".lake", ".git"} for p in d.rglob("*.lean"))])
    for p in files:
        rel = p.relative_to(ROOT)
        if not rel.is_relative_to(SOURCE_DIR):
            raise SystemExit(f"Unexpected Lean source outside {SOURCE_DIR}: {rel}")
        if p.is_symlink():
            raise SystemExit(f"Unexpected symlink at {rel}")
        raw = p.read_text(encoding="utf-8")
        if len(raw.splitlines()) > 10000:
            raise SystemExit(f"More than 10000 lines in {rel}")
        # The comparison checker validates the complete statement syntax and
        # returns the full Challenge with only the four stubs removed.
        code = code_only(surface if rel == CHALLENGE else raw)
        if rel != CHALLENGE and re.search(r"(?m)^.*\bimport\s+(?:all\s+)?Challenge\b",code):
            raise SystemExit(f"Trusted statements imported in {rel}")
        if not re.match(r"\s*module\b",code):
            raise SystemExit(f"Missing module header in {rel}")
        tokens=re.findall(r"\b(?:axiom|sorry|sorryAx|admit|native_decide|ofReduceBool|ofReduceNat|unsafe|implemented_by|run_cmd|elab|macro|initialize|opaque)\b",code)
        if tokens or "debug.skipKernelTC" in code:
            raise SystemExit(f"Review {rel}, found {tokens}")
    print(f"Source check passed for {len(files)} Lean files.")

if __name__=="__main__":
    main()
