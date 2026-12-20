"""Replay the finite certificates, fail on assertions, print in family order."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
import sys

if not __debug__:
    raise RuntimeError("Run without PYTHONOPTIMIZE")
root = Path(__file__).resolve().parent


def check(row):
    return run([sys.executable, "-B", str(root / f"r{row}.py")],
               check=True, capture_output=True, text=True).stdout


if __name__ == "__main__":
    with ThreadPoolExecutor(max_workers=3) as pool:
        rows = (1, 121, 169, 289, 361, 529)
        for row, output in zip(rows, pool.map(check, rows)):
            print(f"Family {row}")
            print(output, end="")
