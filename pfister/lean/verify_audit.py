"""Compare Lean's output with every declared audit target, including names."""
from pathlib import Path
import re
import sys


def verify(source, output):
    expected = re.findall(r"^#print axioms (\S+)$", source, re.MULTILINE)
    if not expected or len(expected) != len(set(expected)):
        raise ValueError("Empty or duplicate declaration list")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    checked = []
    for line in output.splitlines():
        if "depends on axioms" not in line and "does not depend on any axioms" not in line:
            continue
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
        if not match:
            raise ValueError(f"Malformed audit line: {line}")
        name, deps = match.groups()
        terms = deps.split(", ") if deps else []
        if set(terms) - allowed or len(set(terms)) != len(terms):
            raise ValueError(f"Unexpected dependencies for {name}: {terms}")
        checked.append(name)
    if sorted(checked) != sorted(expected):
        raise ValueError(f"Missing {set(expected)-set(checked)}, unexpected {set(checked)-set(expected)}, or duplicates")
    return len(expected)


if __name__ == "__main__":
    count = verify(Path("Audit.lean").read_text(), Path(sys.argv[1]).read_text())
    print(f"Verified standard dependencies for all {count} listed declarations.")
