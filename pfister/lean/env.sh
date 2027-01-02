#!/bin/bash
set -eu
cd "$(dirname "$0")"
base="$PWD"
project="${PRIME_PROJECT:-$base/../../prime-rotations/lean/PrimeRotations}"
export LEAN_PATH="$base/.build:$(cd "$project" && lake env printenv LEAN_PATH)"
mkdir -p .build/Ring
exec "$@"
