"""Resolve project modules from the source directory configured by Lake."""
from pathlib import Path
import tomllib

ROOT = Path(__file__).resolve().parents[1]
SOURCE_DIR = Path(tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))["srcDir"])


def source_file(module):
    """Return the repository-relative source path for a Lean module."""
    return (SOURCE_DIR / Path(*module.split("."))).with_suffix(".lean")
