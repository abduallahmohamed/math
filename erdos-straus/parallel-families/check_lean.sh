#!/bin/sh
# Usage: sh check_lean.sh [path to a Lean project with compiled Mathlib]
set -eu
cd "$(dirname "$0")"
project=${1:-../../prime-rotations/lean/PrimeRotations}
project=$(cd "$project" && pwd)
toolchain=$(cat "$project/lean-toolchain")
tmp=$(mktemp -d)
trap 'python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$tmp"' EXIT
LEAN_PATH="$tmp:$project/.lake/build/lib/lean"
for lib in "$project"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
export LEAN_PATH
(cd ../research-2026-12-15 && lean "+$toolchain" -j2 -o "$tmp/Class121.olean" Class121.lean)
lean "+$toolchain" -j2 FamilyExits.lean
lean "+$toolchain" -j2 At71.lean
