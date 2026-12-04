#!/usr/bin/env bash
# Source-based coverage of primerot.h from the unit tests (default build plus the
# PR_NO_BUILTINS / PR_NO_INT128 variants, which compile the portable fallbacks) and
# the Lean cross-check.
#   ./coverage.sh [llvm-bin-dir]      (default /opt/homebrew/opt/llvm/bin)
# Prints the llvm-cov summary for primerot.h; writes build/cov/primerot_h_coverage.txt
# (annotated source with branch counts) and build/cov/functions.txt.
set -euo pipefail
L=${1:-/opt/homebrew/opt/llvm/bin}
cd "$(dirname "$0")"
mkdir -p build/cov && rm -f build/cov/*.profraw
F=(-std=c99 -O0 -fprofile-instr-generate -fcoverage-mapping)
"$L/clang" "${F[@]}" test_primerot.c -o build/cov/test -lm
"$L/clang" "${F[@]}" -DPR_NO_BUILTINS test_primerot.c -o build/cov/test_nobuiltins -lm
"$L/clang" "${F[@]}" -DPR_NO_INT128 test_primerot.c -o build/cov/test_noint128 -lm
"$L/clang" "${F[@]}" cross_check.c -o build/cov/xc -lm
for t in test test_nobuiltins test_noint128; do LLVM_PROFILE_FILE=build/cov/$t.profraw ./build/cov/$t > /dev/null; done
LLVM_PROFILE_FILE=build/cov/xc.profraw ./build/cov/xc lean_crosscheck.txt crosscheck_corpus.txt > /dev/null
"$L/llvm-profdata" merge -o build/cov/all.profdata build/cov/*.profraw
OBJ=(build/cov/test -object build/cov/test_nobuiltins -object build/cov/test_noint128 -object build/cov/xc)
"$L/llvm-cov" report "${OBJ[@]}" -instr-profile=build/cov/all.profdata -show-functions primerot.h > build/cov/functions.txt
"$L/llvm-cov" report "${OBJ[@]}" -instr-profile=build/cov/all.profdata primerot.h
"$L/llvm-cov" show "${OBJ[@]}" -instr-profile=build/cov/all.profdata -show-branches=count primerot.h > build/cov/primerot_h_coverage.txt
echo "uncovered lines:";   grep -E '^ *[0-9]+\| +0\|' build/cov/primerot_h_coverage.txt || true
echo "branches never taken one way:"; grep -E 'Branch \(' build/cov/primerot_h_coverage.txt | grep -E '\[True: 0,|False: 0\]' | sed 's/^[ |]*//' | sort -u || true
