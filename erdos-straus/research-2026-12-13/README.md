# Erdős–Straus research · 13 December 2026

This snapshot records calculations and arguments toward expressing 4/p as a sum of three positive unit fractions. **The general conjecture remains open in this work.** The date identifies this version of the work. Priority and novelty have not been established.

## What the calculations show

| Test | Result | Scope |
| --- | --- | --- |
| Combined search | 333 primes escaped the preliminary checks and shifts through 31. All 333 had a solution by shift 55. | Primes p ≡ 1 modulo 24 through 100 billion |
| Shared factors | The restricted search, allowing the remainder to stay whole, recovered all 333 cases by cutoff 143. | The same selected records |
| All seven families | A residue class with least quadratic nonresidue 11 escaped every recipe through modulus 1,000,003. | Primes in that class, using Dirichlet’s theorem for infinitude |
| Family 3 | No match below 11¹³. | Family 3 alone on a narrower residue class |
| Families 1 and 2 | No match below 4 × 13 × 11²². | These two families alone on a further restricted class |

A shift and a recipe modulus measure different parameters. Failure at a bounded modulus leaves other decompositions possible.

## Evidence and provenance

- [Research notes](duality.md) include derivations, failed approaches, reproduction commands and a literature comparison. [The report](index.html) opens offline and includes historical comparisons.
- [Many small prime shifts](growing-shifts.md) is an argument awaiting review. It allows an exceptional set and does not resolve the pointwise question.
- [Runbook](RUN.md) covers the full combined scan, its independent check and the [333 retained records](big.check). [Family definitions](families.py) implement the seven recipes based on [Salez](https://arxiv.org/abs/1406.6307). The notes discuss related work by Dahan and others.

The checker, records, scripts and text outputs were collected from the 13 December research run. This directory uses local imports, omits obsolete worktree instructions and normalizes trailing spaces in the recurrence output. The [history](../history/README.md) preserves the earlier experiments and their limitations.

## Quick verification

Use Python 3.10 or newer with SymPy and a C11 compiler. Run from this directory with assertions enabled. These commands replay the retained records and the two Family 3 searches.

```sh
nice -n 10 python3 validate_grow.py
nice -n 10 python3 f3_lift.py
nice -n 10 python3 f3_lift.py 1000000000
nice -n 10 python3 f3_direct.py 1000000000
```

The record check should print `exact verification passed`. Both Family 3 checks should report 70,439 candidates and an empty list for the (2,15) class. The quick checks use the saved records. Follow the runbook to regenerate them.
