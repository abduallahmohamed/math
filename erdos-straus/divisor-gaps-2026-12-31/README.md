# Sharp divisor gaps, equality orbits and exceptional counts in Type I Erdős–Straus decompositions

[Abduallah Mohamed](https://orcid.org/0000-0002-6074-6010) · Astra (AI coauthor) · 31 December 2026 · Preprint

[Nine-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proofs](lean/) · [Numerical certificates](records.txt)

We classify when a divisor below $P/4$ attains the sharp gap in a Type I decomposition. We give bounds on both sides of $P/4$ and count the equality cases, exceptional prime rows and nearby divisors. For every $\varepsilon>0$, the number of exceptional marked prime rows up to $X$ is $O_\varepsilon(X^\varepsilon)$. The proof includes [Linnik’s theorem](lean/Linnik.lean) and [its application to rows](lean/LinnikRows.lean).

The results concern existing decompositions. The Erdős–Straus conjecture remains open. Section 1 explains the overlap with the [earlier sharp-gap paper](../sharp-gap-2026-12-15/).

## Build

Run from the directory containing paper.tex with TeX Live, latexmk and an unoptimized Python 3.9+ interpreter.

    latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex
    python3 -B check.py
    python3 -B records.py > replay.txt
    cmp records.txt replay.txt
    python3 -B lean/check_valley.py

check.py tests the equality recurrences by exact integer arithmetic and includes a negative control changing z to z+1. Its deterministic totals are 1206 lower and 203 upper rows. The scripts test overlapping families, so do not add the Valley sample to these totals. The upper control uses squarefree numbers in the indicated progression, which include the prime inputs y used in the proof. No finite control proves a count or a universal assertion.

## Lean

The verification package includes 82 Lean modules, including 24 original modules developed with OpenResearch. They need the Lean toolchain and a built Mathlib dependency tree. The versions used were leanprover/lean4:v4.37.0-rc2 and Mathlib commit 0c200c9b54fe785fbaeea52be8f47c60245788bc. From a folder with that same mathlib project layout, use its absolute path as the argument. In this repository the argument can be omitted if the pinned PrimeRotations dependencies are built.

    sh lean/replay.sh /absolute/path/to/PrimeRotations
    python3 -B audit.py
    cat lean/build/Linnik.log lean/build/LinnikRows.log

The script expects elan, the pinned lean-toolchain file in that project, and compiled dependencies under .lake/packages. It writes to lean/build. The bundle ships source and logs, without compiled libraries. Rebuild in a fresh extraction to keep the original logs.

To install the dependencies in a fresh copy using the included Lean and Mathlib pins, use the following alternative. It requires network access. The release checks used the prebuilt project above.

    (cd lean && lake update && lake exe cache get)
    sh lean/replay.sh "$PWD/lean" > lean/run.log
    python3 -B audit.py

## Evidence by claim

All three counts are unconditional Lean theorems. They give positive constants bounding errors or totals for every real cutoff X ≥ 1. The nearby-divisor constant depends only on ε. The prime estimate holds for each positive ε with an ε-dependent constant. It gives no explicit numerical threshold or universal existence result.

| Claim | Lean entry points | Scope |
|---|---|---|
| Section 2 | Counts.valid_iff, Counts.equality_iff, IntegralGap.kernel_iff, IntegralGap.kappa_intrinsic | Rational equation and auxiliary coordinates. The common divisor product agrees with the squarefree representation. |
| Theorem 1 | IntegralGap.bounds, IntegralGap.unbounded, UpperFamily.unbounded | Both gaps and unbounded attainment for integer inputs. |
| Theorem 3 | Multiple.Valley.equality_necessary, Multiple.Valley.equality_family, Counts.equalityCount | Both index sequences, squarefree density, positive Euler product and fourth-root error for all marked rows and distinct inputs. |
| Prime sharpness | Multiple.Valley.sharp | Exact 21-digit prime, ν = 17 and equality. |
| Theorem 4 | Linnik.harmonic, Linnik.denseSmooth, Linnik.smoothJacobi, AddSieve.offDiag, AddSieve.bound, Linnik.uniform, Counts.Hit.parameter, Counts.rareCountEps, Counts.primeEqualityCountEps | Uniform bound for primes with ν(p) > X^ε, then Oε(X^ε) marked rows and prime equality cases. No Linnik hypothesis is supplied. |
| Appendix A | Stepanov.bound, PolyRows.forward, PolyRows.backward, Mertens.lower, Denom.bound, Rare.bound, Counts.rareCount, Counts.primeEqualityCount | Polynomial estimate, modular reductions, sieve and count of all exceptional prime rows with exponent 1/20. |
| Theorem 5 | Window.reduce, SeedCount.bound, Window.targetCount, Window.realBound | Finite dyadic windows of marked rows and bound by a constant times C^(1+ε). |
| Section 7 | Records, Lucas61, Prime536, Least536, Sizes, Composite277 | Integer rows, gcd, digit counts, 536-digit construction, both primality and least-nonresidue certificates, and the composite witness. |

Read LinnikRows.lean, CountFinal.lean and WindowFinal.lean for the final statements. Linnik.uniform bounds every finite collection of qualifying primes by a constant depending only on ε. Theorem 4 counts rows with their choice of R. The proof uses injectivity for fixed index and the growth of the orbit. The independent polynomial proof in Appendix A has a weaker exponent.

The clean build ran in two batches, with the eight new modules compiled after their dependencies. The combined transcript is in lean/run.log. Each compilation writes a module log under lean/build. The audit checks the source and printed axiom dependencies, verifies that key declarations are reported and repeats the Python controls. A fresh compilation is the authoritative proof check.

## Numerical certificates

records.txt gives the full integers including the third denominator Pz. records.py independently checks the 61- and 536-digit primes and ν, and a compositeness witness for the 277-digit example. The 536-digit input is a separate constructed prime. No exhaustive interval or record is claimed. Each prime power in P−1 divides the order of some unit. Lean uses the single base 1289 for the 536-digit input. Python allows a different base for each prime divisor. The following assertion must fail because base 1 has order 1.

    python3 -B -c 'from records import lucas; lucas(7,[2,3],[1])'

## Literature review

See paper.tex for the references. To update priority, search public preprints and papers for combinations of Erdos Straus, Type I, divisor of e or Q, least quadratic nonresidue, squarefree kernel, Vieta, descent, and larger sieve. Compare statements in the variables e=s, d=D, y=c_ET²d as well as literal constants. No search is exhaustive. Confirm most recent versions and verify bibliography before submission.
