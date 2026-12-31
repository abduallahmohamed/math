#!/bin/sh
set -eu
cd "$(dirname "$0")"
project=${1:-../../../prime-rotations/lean/PrimeRotations}
project=$(cd "$project" && pwd)
mkdir -p build
LEAN_PATH="$PWD/build:$project/.lake/build/lib/lean"
for lib in "$project"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
export LEAN_PATH LEAN_NUM_THREADS=1
for x in Joint Placement Moments Paths Saturation Deficit Range DualSign Height Offset Second Multiple Ordinary Minimum Character Trio NoWhole Seed Valley ValleyBound ValleyMain ValleySharp ValleySeries WindowOrbit IntegralGap KernelGap UpperGap Equality UpperFamily PrimeCase Growth Records Sieve OrbitClass Paper Lucas61 RowData EqualityRow Codes DensityDefs TailBound ShortUpper ShortLower DensityResidue Density DensityProduct DensitySandwich CountFinal SeedCount WindowCount WindowReduce WindowFinal RareCore RareRows StepDefs StepConstraints StepDerivatives StepSparse StepNonzero StepMultiplicity StepArithmetic StepReal Stepanov Mertens Denom PolyRows Rare Kappa AllCounts Statement Sizes Least536 Prime536 Composite277 Harmonic DenseSmooth OffDiag Variance AddSieve Fibers Linnik LinnikRows; do
 echo "$x"
 nice -n 10 lean "+$(cat "$project/lean-toolchain")" -j1 -o "build/$x.olean" "$x.lean" > "build/$x.log" 2>&1 || { tail -15 "build/$x.log"; exit 1; }
 if grep -E 'sorry|error:|warning:' "build/$x.log"; then exit 1; fi
done
nice -n 10 python3 -B check_valley.py
