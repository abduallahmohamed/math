"""Locate archived inputs and the standalone family and shift checkers."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CLAUDE = HERE.parent / "claude" / "erdos-straus"
SNAPSHOT = HERE.parents[1] / "research-2026-12-13"
sys.path.insert(0, str(SNAPSHOT))
