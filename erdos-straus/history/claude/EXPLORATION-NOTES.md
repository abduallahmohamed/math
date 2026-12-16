# Erdős–Straus exploration notes · 4–13 December 2026

Historical extract from the Claude research branch. This preserves the original section numbers, including superseded estimates, withdrawn claims and open tasks. The working directory in the Lean command and the private explainer link have been replaced with repository paths. The reported measurements and reviews describe the original experiments. They have not all been independently repeated.

Status words used below:
- **proved** = mathematical proof (and machine-checked where stated)
- **measured** = computed exhaustively or on a stated sample
- **estimated** = Monte Carlo or fitted, with stated checks
- **conjecture** = believed, not proved
- **withdrawn** = was claimed, then found wrong or unsupported

## 1. One-page summary

| # | Thread | Outcome | Status |
|---|--------|---------|--------|
| 1 | Erdős–Straus: existence check | Every n ≡ 1 (mod 24) in [10^17, 3,754,757,669,284,741,119] has a solution | measured; first tenth of range used an older engine build |
| 2 | Erdős–Straus: seven identity families | Each family always gives a correct solution | proved, Lean 4 |
| 3 | Erdős–Straus: limit law of the key | Share of primes with key > K is a fixed exact number; 91/1056 for K=30, 82472845/12097437696 for K=100 | proved (argument) + exact evaluation confirmed by 3 independent recomputations |
| 4 | Erdős–Straus: key of every prime ≤ 10^11 and samples to 10^18 | Every prime has a key; largest 2183 (≤10^11), 3639 (sample near 10^18) | measured |
| 5 | Erdős–Straus: deep tail of the limit law | δ(K) down to about 10^-19 at K ≈ 30000 | estimated |
| 6 | Erdős–Straus: growth conjecture | key(p) ≤ C (log p)^c for some fixed c; c ≥ 3 indicated, value unknown | conjecture |
| 7 | Erdős–Straus: hard-case stability | Among sieve survivors, depth distribution does not depend on size | conjecture (measured 19 → 1000 digits) |
| 10 | Transformer "hardness model" for Erdős–Straus | Predicts class of a number well, hard-case difficulty poorly (R² 0.12) | measured; counterexample-by-model idea closed |

What none of this is: a proof of Erdős–Straus, or a counterexample to it.

---

## 2. Erdős–Straus

### 2.1 The problem

4/n = 1/x + 1/y + 1/z in positive integers, for every n ≥ 2 (Erdős–Straus, 1948). Open. It reduces to primes.
Identities with small modulus leave only n ≡ 1 (mod 24); more precisely six classes mod 840. Mordell: no
polynomial identity can cover a residue class that contains a square, so no finite set of identities finishes it.

### 2.2 Solution shapes and the seven families (`erdos-straus/families.py`)

For prime n every solution has one of two shapes (A, B, C, D positive integers):

- shape I : 4ABCD = A + B + nC  ⇒ 4/n = 1/(nBCD) + 1/(nACD) + 1/(ABD)
- shape II: 4ABCD = n(A + B) + C ⇒ 4/n = 1/(BCD) + 1/(ACD) + 1/(nABD)

| Family | Parameters | Condition on n | Modulus | Shape |
|---|---|---|---|---|
| F0 | prime q | n ≡ 0 (mod q) (scale a solution for q) | q | – |
| F1 | A, B, E with E ∣ A+B | n ≡ −E (mod 4AB) | 4AB | I |
| F2 | A, B, k with k ∣ A+B | nk ≡ −1 (mod 4AB) | 4AB | II |
| F3 | B, C, D | nC ≡ −B (mod 4BCD−1) | 4BCD−1 | I |
| F4 | B, D, E | n ≡ −(4B²D + E) (mod 4BDE) | 4BDE | I |
| F5 | B, C, F, gcd(F,4BC)=1 | n ≡ −F (mod 4BC), nB ≡ −C (mod F) | 4BCF | II |
| F6 | B, D, F with F ∣ 4B²D+1 | n ≡ −F (mod 4BD) | 4BD | II |
| F7 | C, D, F, gcd(F,4CD)=1 | n ≡ −F (mod 4CD), n² ≡ −4C²D (mod F) | 4CDF | II |

`families.entries(m)` lists every entry whose modulus is exactly m; `tested_entries(m)` keeps those that pass an
exact rational check on three large n (in practice it rejects nothing for m ≤ 100); `triple(n, fam, params)`
builds the three denominators and asserts the identity with `Fraction`.

**Proved (Lean 4 + Mathlib), `erdos-straus/lean/ErdosStrausFamilies.lean`:** `sol_of_shapeI`, `sol_of_shapeII`,
`F1` … `F7`. Statement form: for natural numbers with the stated divisibility conditions,
∃ x y z > 0 with (4:ℚ)/n = 1/x + 1/y + 1/z. No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
One harmless warning (unused hypothesis `hD` in `F6`). Compiled with the Mathlib already built for the
prime-rotations project:

    cd prime-rotations/lean/PrimeRotations
    lake env lean ../../../erdos-straus/history/claude/erdos-straus/lean/ErdosStrausFamilies.lean

### 2.3 Existence check to 3.75 × 10^18

**Engine** `es_engine.c` (usage `es_engine Nlo Nhi threads out_prefix`), driven by `runner.py` (8 blocks per
window, resumable, records engine hash).

Sieve design:
1. Stage 1: residue set R = 147,348 classes mod G = 892,371,480 = 2³·3·5·7·11·13·17·19·23 not solved by any
   identity with modulus dividing G (`build_R.py` → `R_7.npy`). Class counts by number of primes match Salez:
   2, 6, 34, 192, 1507, 13380, 147348.
2. Stage 2: 32 primes 29..179 with per-class bit masks, moduli q·d ≤ 300000, d ∣ G (`build_tables.py` →
   `tables/masks.bin`); first 12 primes as dense 64-bit periodic patterns over k (n = r + kG).
3. Stage 3: 198 "generic" primes 181..1499 with d ∣ 24 (`build_generic.py` → `tables/generic.bin`).
4. Perfect squares set aside (identities cannot solve them) and handled by `squares.c`.
5. Survivors: deep search (F1 up to s ≤ 60000, then F3, F2) → certificate line `C n fam p1 p2 p3`, or `U n`.

| Range | Candidates after stage 1 | Survivors certified | Unresolved | Notes |
|---|---|---|---|---|
| 10^17 → 10^18 | 148,607,617,984,420 | 107,174 | 0 | older engine build (`run_v1/`, 8 windows); 89 certificates of family 3 |
| 10^18 → 3,754,757,669,284,741,119 | 454,864,417,062,912 | 334,308 (all family 1) | 0 | current build, 23 windows (`run/`) |
| total | | 441,482 | 0 | |

Re-run of 10^17 → 10^18 with the current build: 2 of 8 windows done, stopped on request. Resume with
`python3 runner.py 100000000000000000 999999999999999999 5`.

Squares: 540,497,658 square roots s (316,227,766 … 1,937,720,740, coprime to 6), 8,746 nested squares,
0 failures, largest depth 7,327.

Validation:
- `validate.py` (window 10^17 … 1.149×10^17): 1,709 certificates exact; squares 2,424,064 equal engine count;
  stage counters equal on 9.4 M candidates; 3,000 stage-2 kills rebuilt exactly.
- `verify_run.py`: certificates exact, square counts match (72,905,499 and 100,002,430), windows tile the range.
  Hard asserts; prints "ALL CHECKS PASSED".
- `audit_sieve.py`: 199,200 stage-1 + 200,798 stage-2 + 404 generic kills traced to an entry and an exact
  triple (+40 squares): 0 failures.
- `validate_blocks.py`: tables equal logged entries; tiny-block engine vs Python on 442,007,863 candidates: all
  counters equal.
- Independent Opus code review: no soundness bug. Issues raised and fixed: verify printed instead of asserting;
  integer arguments parsed through float (run started at 10^18 instead of 10^18+1, harmless overlap); candidate
  counter over-counted at window edges (coverage was complete). Issue still open: old-engine provenance of the
  first range.

Prior work reaches 10^17 (Salez 2014) and 10^18 (Mihnea–Dumitru 2025). No record is claimed.

### 2.4 First ruler: "depth" (family 1 only) — superseded

depth(n) = smallest A+B (gcd(A,B)=1) with E ∣ A+B and 4AB ∣ n+E. Code: `smallscan.c`, `labeler.c`,
`depth_big.py` (exact, any size; checked on 130 numbers up to 1,281 digits against brute force).

Measured:
- Hard cases (sieve survivors) 10^17–10^18: median 475, 90% 1281, 99% 2480, max 9702; second range max 10,266
  at n = 2,438,260,132,628,360,041. Two ranges agree (KS 0.0042 vs noise 0.0049).
- All non-squares ≤ 10^10 (`scan_1e10.*`): 0 failures; composite record 10,391 at 5,838,812,665.
- All primes ≡ 1 (mod 24) ≤ 10^11 (`pscan_1e11.*`, 514,742,404 primes): records 591 (10^7), 791 (10^8),
  1547 (10^9), 2130 (10^10), 3219 (10^11, p = 91,893,825,769).
- Designed hard-type numbers 16–1281 digits (`scale_test.py`, `model/scale_vs_model.py`): medians 453–479 vs
  475 at 19 digits; none unsolved.

**Why it was dropped (12 Dec).** Depth looks at family 1 only. A prime can have a tiny solution from another
family and still a huge depth. Classifying the worst prime of each of 63,579 blocks: none is a sieve survivor;
the record prime 91,893,825,769 (depth 3219) is solved by the sieve at prime 181 and has key 19. Near 10^18
depth was computed only for the 441,482 survivors out of roughly 10^16 primes, so 10,266 is not the record
there. Conclusions about growth drawn from depth are void.

What survives from this phase: conjecture "hard-case stability" (2.9, item B) and the depth tools.

### 2.5 Second ruler: the key (all seven families)

**Definition.** S_m = residues r mod m solved by some F1–F7 entry of modulus exactly m (F0 excluded). For a
prime p ≡ 1 (mod 24): key(p) = least m with p mod m ∈ S_m.

Caveat (all three jurors): key is relative to this family list and parametrisation; it is "least modulus within
Salez's list", not an intrinsic invariant. A single solution can sit in several families with different moduli.

Code:
- `build_keytab.py M threads` → `keytab.bin` (bitset of S_m for m ≤ M, filtered to residues a prime ≡ 1 mod 24
  can have) and `keytab_fam.json`. M = 40000: 18,800 moduli with entries, 457,394 residues, 7 s.
- `keyscan.c`: `keyscan NMAX threads out_prefix [NMIN]`. Deterministic Miller–Rabin, scans moduli ascending.
  Outputs `.blocks` (per block of 65,536 values n = 25+24k: max key and the prime), `.hist` (key, count),
  `.fail` (primes with no key ≤ table limit).
- `validate_key.py prefix`: for the 40 largest and 160 random block maxima, recompute the key directly from
  `families.entries` with exact triples and check minimality; negative control (same entry on n+24 must fail).

Runs:

| Run | Range | Primes | No key | Largest key | Time (5 threads) | Files |
|---|---|---|---|---|---|---|
| smoke | ≤ 10^8 | 719,781 | 0 | 923 | 0.6 s | `kscan_1e8.*` |
| full sweep | ≤ 10^11 | 514,742,404 | 0 | 2183 (p = 82,261,096,009; F3 (6,91,1)) | 14 min | `kscan_1e11.*` |
| window | [10^13, +2.4×10^10] | 100,217,333 | 0 | 2124 | not recorded | `kscan_w1e13.*` |
| window | [10^15, +2.76×10^10] | 99,887,861 | 0 | 2084 | not recorded | `kscan_w1e15.*` |
| window | [10^17, +3.13×10^10] | 99,947,670 | 0 | 2456 | not recorded | `kscan_w1e17.*` |
| sample | [10^18, +1.7×10^11] | 512,737,760 | 0 | 3639 (p = 1,000,000,121,118,004,561; F3 (26,7,5)) | 37 min | `kscan_1e18.*` |

Validation of the key: 104/104 (10^8), 200/200 (10^11), 200/200 (10^18) exact with minimality; negative control
rejected each time. Juror re-implementations: Opus matched the full histogram of all 719,781 primes ≤ 10^8
with code that does not use the table; Fable re-derived S_m for every m ≤ 3700 with 0 differences and
re-checked 4,172 primes ≤ 4×10^5 and 11 record primes.

Records (largest key over all primes ≤ N):

| N | record | ÷ (ln N)² | ÷ (ln N)³ |
|---|---|---|---|
| 10^7 | 331 (p = 9,275,281) | 1.27 | 0.079 |
| 10^8 | 923 (p = 43,371,241) | 2.72 | 0.148 |
| 10^9 | 1159 (p = 232,864,921) | 2.70 | 0.130 |
| 10^10 | 1871 (p = 4,235,155,681) | 3.53 | 0.153 |
| 10^11 | 2183 (p = 82,261,096,009) | 3.40 | 0.134 |

(An earlier table gave 436 for 10^7; that prime, 10,910,881, is above 10^7. Caught by two jurors.)

Keys of the old depth "records": 91,893,825,769 → 19; 15,381,104,281 → 227; 2,438,260,132,628,360,041 → 1135.

Distribution near 10^18 (512.7 M primes): key 7: 50.0%, 11: 15.0%, 15: 17.5%, 19: 2.92%, 23: 5.97%,
31: 1.44%, 39: 2.39%, 43: 0.34%, 47: 1.26%; key ≤ 23: 91.4%; key > 100: 0.6818%. Median 7–11, 99% ≤ 83.

Tail frequencies by height:

| height | key > 100 | > 300 | > 600 | > 1000 | > 1500 |
|---|---|---|---|---|---|
| ≤ 10^11 | 6.796e-3 | 1.934e-4 | 9.83e-6 (5062) | 6.49e-7 (334) | 5.05e-8 (26) |
| 10^13 | 6.812e-3 | 1.983e-4 | 1.046e-5 (1048) | 8.18e-7 (82) | 7.98e-8 (8) |
| 10^15 | 6.810e-3 | 2.004e-4 | 1.111e-5 (1110) | 9.51e-7 (95) | 1.60e-7 (16) |
| 10^17 | 6.810e-3 | 2.028e-4 | 1.151e-5 (1150) | 8.91e-7 (89) | 1.30e-7 (13) |
| 10^18 | 6.818e-3 | 2.037e-4 | 1.161e-5 (5951) | 8.62e-7 (442) | 9.36e-8 (48) |

Reading: stable from 10^13 up at > 100 and > 1000; a slow rise remains at > 300 and > 600 (about 3 standard
errors between 10^13 and 10^18); the ≤ 10^11 column is low because small primes have not converged.

### 2.6 Theorem: the key has a limit law

**Theorem.** Fix K. Let L = lcm(24, all m ≤ K with S_m ≠ ∅). Among primes p ≡ 1 (mod 24), the set with
key(p) > K has natural density

    δ(K) = #{u ∈ (Z/L)^× : u ≡ 1 (mod 24), u mod m ∉ S_m ∀ m ≤ K} / #{u ∈ (Z/L)^× : u ≡ 1 (mod 24)}.

Proof: each entry solves its whole class (Lean, 2.2), so "key > K" depends only on p mod L; primes are
equidistributed over units mod L (prime number theorem for arithmetic progressions); 24 ∣ L.

Exact evaluation (`exact_share.py K`, K ≤ 120): every modulus ≤ 120 with entries is c·q with c 7-smooth and at
most one prime q ≥ 11 to the first power, so given u mod the 7-smooth core the conditions at different q are
independent.

| K | δ(K) | value | moduli | core modulus |
|---|---|---|---|---|
| 30 | 91/1056 | 8.61742% | 14 | 15120 |
| 100 | 82472845/12097437696 | 0.68173813% | 50 | 302400 |

Measured against it: K=30: 8.61458% (≤10^11), 8.61854% (10^18). K=100: 0.679582% (≤10^11), 0.681764% ± 0.00036%
(10^18). The 10^11 figure is about 6 standard errors low (slow convergence); it must not be cited as agreement.

Independent verification (jury of 13 Dec, Sonnet / Opus / Fable, all "confirmed"):
- K=30 by direct enumeration of all units mod L = 72,681,840: 147,420 of 1,710,720 = 91/1056 (all three).
- K=100: two independent exact re-implementations give the same fraction; Monte Carlo 0.682049% ± 0.000503%
  (2.68×10^8 trials), 0.681627% ± 0.00082% (10^8), 0.68100% ± 0.0041% (4×10^6).
- S_m re-derived for all m ≤ 100 without `families.py`: identical.
- Wording they will sign: the statement is about this family enumeration; it says nothing about Erdős–Straus for
  the remaining primes, nothing about K → ∞, and gives no convergence rate.

Not in Lean: the counting step. It is verified by independent recomputation only.

### 2.7 Deep tail of the limit law (`limit_tail.c`)

A uniform unit mod L is a tuple of independent uniform units modulo each prime power dividing L. Multilevel
splitting: particles conditioned on key > K_j; survivors of K_{j+1} resampled; Metropolis sweeps over the
relevant primes (resample one prime's residue, accept iff still key > threshold); primes not yet relevant are
refreshed. Usage: `limit_tail NPART SWEEPS REPLICAS THREADS SEED levels.txt out.txt`.

Checks: δ(30) = 0.0859 (exact 0.08617), δ(100) = 0.00677 (exact 0.006817); at K = 300, 600, 1000, 1500 it gives
2.04e-4, 1.12e-5, 8.62e-7, 9.38e-8 against measured 2.04e-4, 1.16e-5, 8.62e-7, 9.36e-8.

| Run | Particles | Sweeps | Replicas | Levels | Time | File |
|---|---|---|---|---|---|---|
| 1 | 8000 | 4 | 10 | 30, 100, then ×1.09 to 29,522 | 3 min 41 s | `limit_tail_run1.txt` |
| 2 | 4000 | 12 | 5 | same | not recorded | `limit_tail_run2.txt` |

| K | 1217 | 2882 | 6822 | 10496 | 16150 | 24848 | 29522 |
|---|---|---|---|---|---|---|---|
| log10 δ, run 1 | −6.517 | −8.906 | −11.948 | −13.787 | −15.813 | −18.078 | −19.042 |
| log10 δ, run 2 | −6.556 | −8.957 | −11.986 | −13.819 | −15.851 | −18.105 | −19.067 |

Standard error about 0.01 (run 1), 0.02 (run 2). The runs differ by 0.03–0.05, about 1.5 standard errors.

Local shape −ln δ(K) ≈ K^β: β = 0.40 (300–1500), 0.35 (1500–6000), 0.32 (6000–30000). Single fit over
100 ≤ K ≤ 30000: δ(K) ≈ exp(5.061 − 2.748·K^0.280), within a factor 1.26 everywhere. This is a curve fit.

Predicted record up to N (K with δ(K) = 1/π(N;24,1), independence heuristic):

| N | predicted | observed |
|---|---|---|
| 10^8 | 906 | 923 |
| 10^9 | 1343 | 1159 |
| 10^10 | 1944 | 1871 |
| 10^11 | 2689 | 2183 |
| 10^18 | 15,136 | unknown (sample max 3639) |

Consequence: 0.2·(ln 10^18)³ ≈ 14,240 < 15,136, so "key ≤ 0.2 (log p)³" is expected to fail near 10^18. The
implied growth exponent 1/β rises 2.5 → 2.8 → 3.1 and has not levelled off at the edge of the computation.

### 2.8 The hardness model (transformer) — closed

- Data: `dataset/A_random.csv` (random numbers), `B_stage1.csv` (pass stage 1), `C_final.csv` (survivors),
  labelled by `labeler.c`; `model/prep_data.py` → splits: train 564,978; random held-out 62,829; held-out
  remainder combinations 79,367; next decade 276,373.
- Model `model/train_tokens.py`: 65 tokens (n mod 16 and n mod each of the first 64 odd primes ≤ 313),
  1.72 M parameters, dropout 0.1, best checkpoint by hard-slice score (`level1_best.pt`).
- R² of predicted log-depth: all 0.946; class A 0.976; class B 0.852; class C (hard) 0.121; held-out
  combinations 0.122; next decade 0.121. Gradient-boosted trees baseline: 0.926 overall, 0.041 on hard cases.
- Lead mining (`lead_step1.py`, `lead_step2.py`): predicted-hard numbers are scattered in embedding space
  (cosine 0.869 vs 0.891 ± 0.003); enrichment for remainder 1 mod small primes; dose test: tail share
  0.31% → 0.62%, median flat.
- Jury (Sonnet, Opus, Fable), unanimous: a counterexample cannot be found this way; stop the lead hunt.
- [Archived model explainer](erdos-straus/explainer/index.html).

### 2.9 Conjectures (Erdős–Straus)

**A. Bounded key (current form).** There are constants C, c with key(p) ≤ C (log p)^c for every prime
p ≡ 1 (mod 24). Evidence: 2.5, 2.7. Indicated c ≥ 3; no value proposed. Implies Erdős–Straus.

**B. Hard-case stability.** For numbers that survive the residue sieve, the distribution of depth does not
depend on the size of the number (median 475, tail scale ≈ 500). Measured from 19 to 1,000 digits. Stated for
the depth ruler; not re-examined with the key.

**Open question that does not imply Erdős–Straus:** the decay rate of δ(K) as K → ∞.

### 2.10 Withdrawn claims

| # | Claim | When | Why withdrawn |
|---|---|---|---|
| 1 | depth ≤ (ln n)² for all n | 9 Dec | false for composites with small prime factors |
| 2 | depth/(ln p)³ flat with 5× margin | 9 Dec | ratio kept rising in the 10^11 sweep |
| 3 | worst depth ≈ C·ln p (records grow only by sampling; exponential tail, scale 420) | 12 Dec | jury 3/3: tail is not exponential; the 420 was tuned to the 10^18 point; depth ruler itself flawed |
| 4 | 10,266 is the record depth near 10^18 | 12 Dec | computed only for sieve survivors |
| 5 | record ≤ 10^7 is 436 | 12 Dec | that prime is above 10^7; correct value 331 |
| 6 | key ≤ 0.2 (log p)³ | 13 Dec | deep-tail estimate predicts 15,136 at 10^18 against 14,240 |
| 7 | "0.2 bound holds for every prime below 10^11" | 13 Dec | only checked at record primes |
| 8 | certificate total 427,333 | 9 Dec | a filter dropped one window; correct 441,482 |

### 2.11 Jury log (Erdős–Straus)

| Date | Question | Verdict |
|---|---|---|
| 9 Dec | Can the model find a counterexample? | No (3/3). Harden verification, write an honest paper |
| 9 Dec | Opus code review of engine | No soundness bug; provenance and validation gaps listed |
| 12 Dec | "C·ln p" growth law on depth | Overclaims (3/3) |
| 12 Dec | New ruler (key), code, "0.2 (ln p)³" | Code correct (3/3); key is family-relative; 0.2 not supported |
| 13 Dec | Exact density theorem | Confirmed (3/3) |

---


## 6. Open items

1. Extend the residue table beyond 40000 (to about 100000; ~300 MB, ~15 min build) and rerun `limit_tail` to
   see whether the growth exponent levels off. Declined for now (13 Dec).
2. Finish the re-run of 10^17–10^18 with the current engine (2/8 windows).
3. Exact δ(K) beyond K = 120 (large primes interact).
4. Put the counting step of the density theorem into Lean.
5. Maximum of key(p)/(ln p)³ over all primes ≤ 10^11, not only at records.
6. Re-examine conjecture B (hard-case stability) with the key instead of depth.
7. Expert check of novelty for 2.6 and 2.9 A.
8. Paper draft `erdos-straus/paper/draft.md` (second draft, 13 Dec) needs review.

## 7. File map

    EXPLORATION-NOTES.md                 this file
    erdos-straus/
      families.py                        identities, exact checks
      paper/draft.md                     paper draft
      lean/ErdosStrausFamilies.lean      Lean proofs of F1–F7
      es_engine.c runner.py              existence engine and driver
      build_R.py build_tables.py build_generic.py   sieve tables
      validate.py verify_run.py validate_blocks.py audit_sieve.py   engine validation
      run/ run_v1/                       logs and certificates (current / older build)
      squares.c                          perfect squares
      smallscan.c labeler.c depth_big.py depth ruler (superseded)
      scan_1e*.* pscan_1e*.*             depth sweeps
      growth_law.py growth_law.json      withdrawn depth analysis (do not reuse its numbers)
      build_keytab.py keyscan.c validate_key.py     the key
      kscan_1e8.* kscan_1e11.* kscan_w1e13.* kscan_w1e15.* kscan_w1e17.* kscan_1e18.*   key runs
      exact_share.py exact_share_30.json exact_share_100.json   exact densities
      limit_tail.c limit_levels.txt limit_tail_run1.txt limit_tail_run2.txt   deep tail
      model/                             transformer, lead tests, figures
      dataset/                           labelled samples
      explainer/index.html               model explainer page

Not in git (rebuilt by scripts): compiled programs, `tables/masks.bin`, `keytab.bin`, `keytab_fam.json`,
`model/data.npz`, two extra model checkpoints.

## 8. How to reproduce the main numbers

All from `erdos-straus/`, with `nice -n 10` and 5 threads.

    python3 build_keytab.py 40000 5                 # keytab.bin
    cc -O3 -o keyscan keyscan.c -lpthread
    ./keyscan 100000000000 5 kscan_1e11             # all primes ≤ 1e11 (14 min)
    ./keyscan 1000000170000000000 5 kscan_1e18 1000000000000000000   # sample near 1e18 (37 min)
    python3 validate_key.py kscan_1e11
    python3 exact_share.py 30 ; python3 exact_share.py 100
    cc -O3 -o limit_tail limit_tail.c -lpthread -lm
    ./limit_tail 8000 4 10 5 2026 limit_levels.txt limit_tail_run1.txt

## 9. Literature consulted

- Erdős–Straus (1948); Mordell, *Diophantine Equations* (1969).
- Vaughan (1970): exceptional set ≪ N exp(−c (log N)^{2/3}).
- Elsholtz–Tao (2013), arXiv:1107.1010: counts of solutions; heuristic failure probability exp(−c log³ p).
- Salez (2014), arXiv:1406.6307: modular equations, check to 10^17.
- Mihnea–Dumitru (2025), arXiv:2509.00128: check to 10^18.
- Ionascu–Wilson (2010), arXiv:1001.1100: class index, records to 4.1×10^9.
- Dahan (2026), arXiv:2608.24035 (sections 4.5, 6, 7 read in full): density of primes with no bounded-depth
  witness; different depth measure (his u = 410 at n = 4,160,641 where our depth is 35); no bound for every
  prime; his heuristic power-law model for his curve.
- Dahan (2026), arXiv:2611.08717; Ventas (2026), arXiv:2605.04551; Bello-Hernández et al. (2026),
  arXiv:2606.10922 (abstract level).

No source found states a polylogarithmic bound on a least-modulus or smallest-parameter measure for every
prime, or an exact density as in 2.6. The search was at abstract level plus six papers read.
