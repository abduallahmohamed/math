# Six parallel Erdős–Straus proof attempts

20 December 2026 · **0 of 6 complete families.** A family here consists of the primes in one residue class modulo 840. The earlier [coverage table](../research-2026-12-15/mordell.html) is the baseline. Its seven identities are ways of constructing denominators and are separate from these six input families.

Two results now have Lean certificates. A pair of alternating constructions closes a whole exceptional base class in family 121. A separate proof works for both 289 and 529 on 34 of the 35 nonsquare residues modulo 71. Neither result assumes primality. The residue 17 is an exception to the latter proof, and it gives no conclusion for the square residues.

| Family | New sufficient condition or result | What still needs an argument |
|---|---|---|
| [1](r1.md) | Five formulas with first label 47 for part of the 10 mod 19 branch. They cover 224,363,484 additional classes in the old full table. | Other branches and the cases escaping both factor tests at 47 and 55. The prime 1,032,372,300,961 escapes both and has another solution. |
| [121](r121.md) | All positive integers congruent to 32,881 modulo 210,672. In particular the entire base class 175,944,001 modulo 232,792,560 is settled. | Ten of the eleven exceptional base classes at 2 mod 11 retain uncovered lifts. The separate simultaneous-square branch is also open. |
| [169](r169.md) | For nonsquares mod 37, the paired test at 111 and two repairs leave only residues 13 and 20, both requiring 9 mod 16 and specified factor patterns. | The surviving patterns and the remaining square cases. The prime 22,878,912,169 escapes the paired test. |
| [289](r289.md) | The [71 proof](r529.md) applies here too. At the prime 440,277,049 the smallest possible value of the quotient $f/\gcd(f,p^2-1)$ is 11. | Residue 17 and squares mod 71 after all other tests. It is unknown whether the quotient can always be chosen to be one or a prime power. |
| [361](r361.md) | Every prime nonsquare modulo both 23 and 31. Failure at both would force two different residues modulo 16. | The cases square at one or both primes that survive the other tests. The prime 3,542,727,241 escapes the six new factor rows. |
| [529](r529.md) | Every nonsquare modulo 71 except possibly 17. The factor test additionally covers some squares. | For 17 only two prescribed factor patterns remain. The all-square factor case and three other patterns can still escape at square residues. |

## Scope and overlap

The [121 proof](FamilyExits.lean) verifies the eleven fixed constructions and the alternating pair. In the exceptional branch the union of the eleven rules covers 2,262,200,640 of 3,158,001,000 lifted combinations. That count uses a finer period than the baseline. The [71 proof](At71.lean) checks one list of 34 residues for both families. The two certificates establish positive denominators and the equation after clearing denominators. [Lean output](lean.txt) records their axioms.

The [six finite checks](replay.txt) verify arithmetic and overlaps separately. Counts for 1 and 361 use the old full period. The 361 restrictions leave 1,731,996,799,928 classes there. Each note specifies which tests its counts include. Different lists can solve the same prime. Counts at different periods cannot be added, and none is a percentage of the conjecture proved.

Across all six families there is an [unconditional requirement for a nontrivial factorization](rough.md) on many primes if the quotient above is bounded. The [stronger exclusion](r289.md) assumes Dickson's conjecture. Both concern a restricted ordinary construction.

## Replay

Use Python 3.10 or later with SymPy and assertions enabled. For Lean use the repository's compiled Mathlib project or pass its absolute path to the script. Run from the repository root in Bash or Zsh.

```sh
set -eu -o pipefail
cd erdos-straus/parallel-families
python3 -B replay.py | cmp - replay.txt
sh check_lean.sh | cmp - lean.txt
```

The Python checks reuse the saved December 15 catalogue and the earlier solver. They do not rebuild the original census. The Lean script compiles the earlier Class121 certificate in a temporary directory before checking the two new files. The analytic arguments and factor classifications are outside these Lean proofs.

## Next proof questions

1. At 1 use the coprime pair of residuals to seek a third forced test. Require it to handle the known joint miss.
2. At 121 seek an exhaustive split on the remaining lifts above 200,448,481. The current rules cover 5,880 of its 6,930 lifts. Avoid adding previously covered lifts to the count.
3. At 169 use the distinction between the two controls at 20 mod 37 to test the additional family 5 construction against all surviving patterns.
4. At 289 and 529 test the two residual patterns at 17 mod 71 against the different factorizations forced by their residues modulo 7. Keep the square branch separate.
5. At 361 look for an incompatible condition on the remaining primes square at exactly one of 23 and 31. A useful test must reach a prime missed by the previous rows.
