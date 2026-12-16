#!/bin/sh
set -eu
# Supply an existing Lean project with a compiled Mathlib checkout.
project=${1:-../../prime-rotations/lean/PrimeRotations}
project=$(cd "$project" && pwd)
toolchain=$(cat "$project/lean-toolchain")
LEAN_PATH="$project/.lake/build/lib/lean"
for lib in "$project"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
export LEAN_PATH
exec nice -n 10 lean "+$toolchain" -j1 RetainedPart.lean
