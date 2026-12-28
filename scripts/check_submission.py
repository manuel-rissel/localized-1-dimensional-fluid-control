#!/usr/bin/env python3
"""Block an unfilled name template before invoking hosted Palomar checks."""
from pathlib import Path
import re
import sys

from check_comparison import check_comparison

ROOT = Path(__file__).resolve().parents[1]
RELATIONSHIPS = {
    "I am a responsible author or maintainer",
    "I have approval from a responsible author or maintainer",
}


def check_names(text):
    """Check this project's literal variables. Hosted intake validates the YAML."""
    variables = sorted(set(re.findall(r"\$\{[^}\n]*\}", text)))
    if variables:
        raise SystemExit("Replace the following names in formalization.yaml before preflight\n"
                         + "\n".join("  " + var for var in variables))
    if "${" in text or "TEMPLATE:" in text:
        raise SystemExit("Unresolved template text in formalization.yaml")


def main():
    check_names((ROOT / "formalization.yaml").read_text(encoding="utf-8"))
    if len(sys.argv) > 1 and (len(sys.argv) != 2 or sys.argv[1] not in RELATIONSHIPS):
        raise SystemExit("Select your actual relationship to the formalization.")
    check_comparison(ROOT)
    print("No name variables remain. Hosted preflight checks the full metadata.")


if __name__ == "__main__":
    main()
