# The least identity modulus for the Erdős–Straus equation: an exact distribution and a growth conjecture

**Status: first draft, 13 Dec 2026. Not reviewed by a number theorist. Items marked TODO are open.**

## Abstract

For a prime p ≡ 1 (mod 24) we define key(p) as the least modulus m such that p lies in a residue class mod m
solved by one of seven classical polynomial identity families for 4/n = 1/x + 1/y + 1/z. We prove that for each
fixed K the set of primes with key(p) > K has a natural density among primes ≡ 1 (mod 24), given by an explicit
finite count, and we evaluate it exactly for K = 30 (91/1056) and K = 100 (82472845/12097437696 ≈ 0.6817%).
The seven identities are machine-checked in Lean 4. We compute key(p) for all 514,742,404 primes p ≡ 1 (mod 24)
below 10^11 and for 512,737,760 primes just above 10^18; every one has a key, the largest being 2183 and 3639.
We conjecture that key(p) = O((log p)^3). The conjecture implies the Erdős–Straus conjecture, so it is offered
as a quantitative target, not as something we expect to prove.

## 1. Setting

The Erdős–Straus conjecture (1948) asserts that 4/n = 1/x + 1/y + 1/z has a solution in positive integers for
every n ≥ 2. It reduces to primes, and identities modulo small numbers leave only p ≡ 1 (mod 24) (more
precisely six classes mod 840). Mordell observed that no polynomial identity can cover a class containing a
square, so no finite set of identities settles the problem.

Every solution for prime n has one of two shapes (A, B, C, D positive integers):

- shape I: 4ABCD = A + B + nC, giving 4/n = 1/(nBCD) + 1/(nACD) + 1/(ABD);
- shape II: 4ABCD = n(A + B) + C, giving 4/n = 1/(BCD) + 1/(ACD) + 1/(nABD).

Fixing some parameters and solving for the rest gives seven families (cf. Salez 2014, Prop. 3):

| Family | Parameters | Condition on n | Modulus |
|---|---|---|---|
| F1 | A, B, E with E ∣ A+B | n ≡ −E (mod 4AB) | 4AB |
| F2 | A, B, k with k ∣ A+B | nk ≡ −1 (mod 4AB) | 4AB |
| F3 | B, C, D | nC ≡ −B (mod 4BCD−1) | 4BCD−1 |
| F4 | B, D, E | n ≡ −(4B²D + E) (mod 4BDE) | 4BDE |
| F5 | B, C, F (gcd(F, 4BC) = 1 in the enumeration) | n ≡ −F (mod 4BC), nB ≡ −C (mod F) | 4BCF |
| F6 | B, D, F with F ∣ 4B²D+1 | n ≡ −F (mod 4BD) | 4BD |
| F7 | C, D, F, gcd(F, 4CD) = 1 | n ≡ −F (mod 4CD), n² ≡ −4C²D (mod F) | 4CDF |

**Theorem 1 (machine-checked).** For each family, every positive integer n satisfying the stated condition has
a solution. Lean 4 / Mathlib proof: `lean/ErdosStrausFamilies.lean`, theorems `F1` … `F7`; no `sorry`; axioms
used: `propext`, `Classical.choice`, `Quot.sound`.

## 2. The key

For m ≥ 3 let S_m be the set of residues r mod m such that some entry of F1–F7 with modulus exactly m solves the
class r mod m (enumeration: `families.entries`). For a prime p ≡ 1 (mod 24) define

  key(p) = min { m : p mod m ∈ S_m }.

key(p) is finite exactly when p has a solution (for prime p every solution has shape I or II, and is then
an instance of F1 or F2 respectively). It is defined
relative to this list of families and their parametrisation: one solution can appear in several families with
different moduli, and a different but equally reasonable list could give different values. We make no claim
that key is an intrinsic invariant.

## 3. Exact distribution

**Theorem 2.** Fix K ≥ 3 and let L = lcm(24, all m ≤ K with S_m ≠ ∅). Among primes p ≡ 1 (mod 24), the set with
key(p) > K has natural density

  δ(K) = #{u ∈ (Z/L)^× : u ≡ 1 (mod 24), u mod m ∉ S_m for all m ≤ K} / #{u ∈ (Z/L)^× : u ≡ 1 (mod 24)}.

*Proof.* By Theorem 1, whether key(p) > K depends only on p mod L. All but finitely many primes are units
mod L, and by the prime number theorem for arithmetic progressions primes are equidistributed over (Z/L)^×.
Since 24 ∣ L the primes ≡ 1 (mod 24) are a union of classes mod L. ∎

**Evaluation.** For K ≤ 120 every modulus with entries is c·q with c composed of 2, 3, 5, 7 and at most one
prime q ≥ 11 to the first power, so conditional on u mod the 7-smooth core the conditions at distinct q are
independent, and δ(K) is a short exact sum (`exact_share.py`).

| K | δ(K) exact | value | measured, primes ≤ 10^11 | measured, primes near 10^18 |
|---|---|---|---|---|
| 30 | 91/1056 | 8.61742% | 8.61458% | 8.61854% |
| 100 | 82472845/12097437696 | 0.681738% | 0.679582% | 0.681764% ± 0.00036% |

Both exact values were recomputed independently three times (direct enumeration of all units for K = 30;
independent exact code and Monte Carlo with up to 2.7×10^8 trials for K = 100). The sample near 10^18 agrees
with δ(100). The count below 10^11 is about 6 standard errors low; we attribute this to slow convergence at
small height and do not cite it as agreement.

So the distribution of key over primes has a limit law, with exact rational values for each K. TODO: a method
for δ(K) beyond K = 120, where large primes interact.

## 4. Computations

**Existence.** A separate sieve-and-certificate engine verified that every n ≡ 1 (mod 24) in
[10^17, 3,754,757,669,284,741,119] has a solution: 441,482 sieve survivors, each with an explicit certificate
re-checked in exact arithmetic; perfect squares handled separately (540,497,658 square roots, no failure).
Earlier work reaches 10^17 (Salez) and 10^18 (Mihnea–Dumitru); we do not claim a record. Caveat: the range
10^17–10^18 was produced by an earlier build of the engine; a re-run with the current build is 2/8 complete.

**Key sweep.** `keyscan.c` computes key(p) for every prime p ≡ 1 (mod 24) in a range, using a table of S_m for
m ≤ 40000. No prime lacked a key. Two independent re-implementations reproduce the full histogram below 10^8
(719,781 primes) and the residue table for m ≤ 3700.

| N | largest key for p ≤ N | ÷ (ln N)² | ÷ (ln N)³ |
|---|---|---|---|
| 10^7 | 331 | 1.27 | 0.079 |
| 10^8 | 923 | 2.72 | 0.148 |
| 10^9 | 1159 | 2.70 | 0.130 |
| 10^10 | 1871 | 3.53 | 0.153 |
| 10^11 | 2183 | 3.40 | 0.134 |

Half of all primes have key ≤ 7, 99% have key ≤ 83. Among 512,737,760 primes in [10^18, 10^18 + 1.7×10^11] the
largest key is 3639; this is a sample of about one in 10^7 of the primes at that height and says nothing about
the maximum there. Far-tail frequencies are slightly higher near 10^18 than below 10^11 (key > 600: 11.6 vs 9.8
per million; key > 1000: 0.86 vs 0.65 per million), consistent with slow convergence to the limit law.

**Windows at intermediate heights.** About 10^8 primes each just above 10^13, 10^15 and 10^17, plus the 10^18
sample (files `kscan_w1e13.*`, `kscan_w1e15.*`, `kscan_w1e17.*`, `kscan_1e18.*`); no prime lacked a key.

| height | primes | largest key | share key > 100 | key > 600 (per million) | key > 1000 (per million) |
|---|---|---|---|---|---|
| ≤ 10^11 (all) | 514,742,404 | 2183 | 0.6796% | 9.83 | 0.649 |
| 10^13 | 100,217,333 | 2124 | 0.6812% | 10.46 | 0.818 |
| 10^15 | 99,887,861 | 2084 | 0.6810% | 11.11 | 0.951 |
| 10^17 | 99,947,670 | 2456 | 0.6810% | 11.51 | 0.891 |
| 10^18 | 512,737,760 | 3639 | 0.6818% | 11.61 | 0.862 |

From 10^13 upward the tail frequencies are stable within counting noise at key > 1000 (82, 95, 89 and 442
cases) and rise slowly at key > 600; the lower values below 10^11 reflect convergence to the limit law of
Section 3. Fitting the 10^18 tail as exp(−a·m^β) over 200 ≤ m ≤ 2000 gives the best fit for β between 1/3 and
0.4 (β = 1 fits poorly), i.e. a largest key up to N of order (ln N)^{1/β} with 1/β between 2.5 and 3. Under
those fits the predicted largest key over all primes below 10^18 is about 10,500–12,500. This is an
extrapolation of a fitted tail, not a measurement.

## 5. Conjecture

**Conjecture.** There is a constant C such that key(p) ≤ C (log p)^3 for every prime p ≡ 1 (mod 24).

Evidence: the table above (ratio between 0.08 and 0.16 at the record primes). The data do not separate
exponent 3 from exponent 2 with a larger constant; extrapolations of the measured tail to all primes below
10^18 range from about 7,000 to 28,000, against 0.2 (ln 10^18)^3 ≈ 14,200, so no specific constant is claimed
beyond the tested range. TODO: maximum of key(p)/(ln p)^3 over all primes, not only at records.

The conjecture implies Erdős–Straus. A heuristic reason to expect polylogarithmic growth: if primes behave
like random units for the limit law of Section 3, the largest key up to N is near the K with δ(K) ≈ 1/π(N).
Elsholtz and Tao give a related heuristic failure probability exp(−c log³ p).

## 6. Related work

- Vaughan (1970): the exceptional set up to N has size ≪ N exp(−c (log N)^{2/3}).
- Elsholtz–Tao (2013): counts of solutions; type I/II classification.
- Salez (2014): modular equations, verification to 10^17. Mihnea–Dumitru (2025): to 10^18.
- Ionascu–Wilson (2010): a class index with records to 4.1×10^9; no growth rate.
- Dahan (2026, arXiv:2608.24035): density of primes with no witness of bounded search depth; a different depth
  measure (one parameter bounded); maximum u = 410 below 2×10^7; no bound for every prime is stated.
- Bello-Hernández et al. (2026, arXiv:2606.10922): small parameters suffice below 10^14; no finite set suffices.

We found no statement of a polylogarithmic bound on a least-modulus or smallest-parameter measure for every
prime, nor an exact density as in Theorem 2. The search was by abstract plus six papers read; TODO: expert
check of novelty.

## 7. Limitations

- key is relative to the chosen family list (Section 2).
- Theorem 2 is evaluated only for K ≤ 120; the evaluation is verified by independent recomputation, not in Lean.
- The conjecture is supported on ln p ∈ [16, 25] exhaustively and one sample at ln p ≈ 41.
- Nothing here bears on whether a counterexample to Erdős–Straus exists.

## 8. Reproducibility

`families.py` (identities, exact checks), `build_keytab.py`, `keyscan.c`, `validate_key.py`, `exact_share.py`,
`lean/ErdosStrausFamilies.lean`, `es_engine.c`, `runner.py`, `verify_run.py`. Outputs: `kscan_1e11.*`,
`kscan_1e18.*`, `exact_share_100.json`, `run/`.
