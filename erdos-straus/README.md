# Erdős–Straus research

Abduallah Mohamed · Updated 20 December 2026

The question is whether every integer n ≥ 2 admits positive integers x, y and z with

$$
\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}.
$$

**This work leaves the conjecture open.** This repository records a dated version of the calculations, arguments and limitations. Establishing priority or novelty requires further review.

[Research history](history/README.md) follows the seven Claude revisions through the Codex experiments, with source identifiers, failed approaches and corrections.

## What to read

**20 December 2026.** [Six parallel family proofs and remaining gaps](parallel-families/README.md) includes new Lean certificates for subfamilies of 121, 289 and 529, arithmetic checks in all six families and explicit limits on the claims.

**20 December 2026.** [Divisors of R − 1 and R + 1](neighbor-labels/README.md) gives a working proof that these divisors add no coverage beyond five fixed tests on many primes in two progressions. It also records a counterexample to a different rule based on shared divisors. The [checker](neighbor-labels/verify.py) verifies the finite arithmetic.

**15 December 2026.** [Previous checkpoint](research-2026-12-15/README.md) covers the six classes, bounds, failed approaches and the question that led to the new proof.

**15 December 2026.** [A sharp gap above multiples of the input](sharp-gap-2026-12-15/paper.pdf) proves a restriction on existing family 2 solutions. The [Zenodo preprint](https://doi.org/10.5281/zenodo.25270346) includes the paper, source and formal proof. The [Lean proof](sharp-gap-2026-12-15/) includes the inequality, a construction attaining equality and a divisibility exclusion.

**15 December 2026.** [One-step initial conditions for the Erdős–Straus equation at shift 167](initial-conditions-2026-12-15/paper.pdf) proves two sharp sufficient bounds for a fixed shift. The [reproduction guide](initial-conditions-2026-12-15/) includes exact prime certificates and the limits of two proposed descent rules.

1. [The research snapshot](research-2026-12-13/README.md) covers the combined search through 100 billion and a separate construction that defeats small recipe moduli even when the smallest quadratic nonresidue is 11. The [notes](research-2026-12-13/duality.md) include failed strategies and a comparison with earlier work.
2. [Many small prime shifts](research-2026-12-13/growing-shifts.md) is an analytic draft pending review. Its bound permits infinitely many exceptional inputs.
3. [The earlier least-modulus draft](least-modulus/draft.md) describes the distribution of the first usable recipe modulus. Its extrapolations are estimates. The original large computations have not all been repeated for this snapshot.
4. [The Lean proofs](lean/ErdosStrausFamilies.lean) establish that each of the seven sets of hypotheses gives a solution. The outstanding step is to obtain a solution for every input.

A **shift** chooses a number such as (p+q)/4 to factor. A **recipe modulus** specifies a residue class on which one identity applies. The two cutoffs can differ for the same solution. For example, the [combined search](research-2026-12-13/duality.md) at p = 8,803,369 succeeds at shift 15 using family 2 with A = 1 and B = 254. Its recipe modulus is 4AB = 1,016.

## Reproduction

Follow the [runbook](research-2026-12-13/RUN.md) for the main computation. For Lean, use the repository's pinned Lean and Mathlib environment with its dependencies installed. From the repository root run

```sh
cd prime-rotations/lean/PrimeRotations
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -j2 ../../../erdos-straus/lean/ErdosStrausFamilies.lean
```

The file prints the axioms for F1 through F7. Each reported only `propext`, `Classical.choice` and `Quot.sound` on Lean 4.37.0-rc2. Neither the numerical searches nor the asymptotic draft has been formalized here.

The earlier study includes the identity-table generator, scan and validation code, exact density calculations, recorded histograms and two simulation summaries. The [original archive](history/claude/erdos-straus/) preserves the tracked block lists and certificates. To check the two exact densities and run a small scan without overwriting any saved outputs, start in the repository root with Python 3.10+, SymPy and a C compiler supporting unsigned 128-bit integers and POSIX threads.

```sh
src="$PWD/erdos-straus/least-modulus"
work=$(mktemp -d)
cd "$work"
for k in 30 100; do
  nice -n 10 python3 "$src/exact_share.py" "$k"
  cmp "exact_share_$k.json" "$src/exact_share_$k.json"
done
nice -n 10 cc -O3 -std=c11 "$src/keyscan.c" -pthread -o keyscan
nice -n 10 python3 "$src/build_keytab.py" 400 1
nice -n 10 ./keyscan 1000000 1 smoke
nice -n 10 python3 "$src/validate_key.py" smoke
```

The two densities are 91/1056 and 82472845/12097437696. The small scan covers 9,732 primes. Check for zero misses, a maximum modulus of 303 at 915,961 and rejection of the deliberately altered input. The validation script samples block maxima and can check the same row twice on a one-block run.
