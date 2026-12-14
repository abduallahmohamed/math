# Codex experiments · 13 December 2026

This folder preserves the exploratory steps that led from the [earlier Claude work](../claude/erdos-straus/) to the [dated research snapshot](../../research-2026-12-13/). The order follows the local run sequence. These files do not establish a solution for every prime.

## What changed

1. **Compare the seven families.** `check.py` repeated the 100-million prime test. `bridge.py` checked the additional residue classes at modulus 100. `entries.py` and `sweep.c` produced the three TSV files. Their columns give the least Family 3 modulus, least modulus across all families, and number of primes. A value of 5001 means no hit through 5000. `verify.py` compares the totals by modulus against the earlier histograms at 100 million and 100 billion.
2. **Try prime shifts.** `point.py` compared sufficient conditions with exact factor ratios through one and ten million (`point1.txt`, `point10.txt`). The [frontier search](../../research-2026-12-13/frontier.py) produced the three `frontier-*.txt` lists. `results9.txt` and `results3b.txt` record the runs through one and three billion. `sample.py` used 500 selected records in each of five windows (`selected.txt`). These selected records cannot support a population estimate.
3. **Allow composite shifts and Family 6.** `composite.py`, `paired.py` and `classify.py` compare the variants. In `independent.txt`, the last nine rows count misses in the prime-only, composite-inclusive and Family 6 augmented tests. At shift 31 the three counts were 264, 53 and 33. The C version of the independent sweep superseded the C++ prototype.
4. **Scale the search and explain misses.** `make_scan.py` generated `testq.c`. The file `ratio.c.inc` retains the replacement routine and main program from the original `ratio.c` fragment. It needs the factorization prelude from `testq.c`. Use the [later runbook](../../research-2026-12-13/RUN.md) for a complete scan. `obstruction.py` factors the product of the two shift values. The later `classify_misses.py` handles them separately. `energy.txt` and `fused.txt` preserve outputs for the corresponding scripts in the dated snapshot.
5. **Test powers of 11 and 13.** `probe11.py` and `probe13.py` investigated possible congruence classes. **Do not use a miss from `model11.py` or `trial.py` as a certificate.** Both only checked the least positive representative for one factor. The original model also skipped cases when two residues equaled one. The C++ checker is an early draft. The corrected [Python search](../../research-2026-12-13/local11.py) and [C check](../../research-2026-12-13/local11_check.c) supersede these experiments.

## Quick replay

Run from this directory with Python 3.10 or newer, SymPy and assertions enabled.

```sh
nice -n 10 python3 verify.py
nice -n 10 python3 bridge.py
nice -n 10 python3 paired.py
nice -n 10 python3 classify.py
nice -n 10 python3 sample.py | cmp - selected.txt
```

The archived imports use `research_paths.py` instead of the original local worktree. Text outputs formerly named `selected`, `results9`, `results3b`, `energy.log` and `fused.log` have a `.txt` extension here. Generated binaries, intermediate sieve inputs, build logs, duplicate backups and earlier HTML assembly scripts are omitted.
