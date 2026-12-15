# One-step initial conditions for the Erdős–Straus equation at shift 167

Abduallah Mohamed · 15 December 2026 · Research note

[Read the five-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact checks](verify.py)

Consider primes $p=172A-167>167$ with $6\mid A$. Count the prime factors of $A$ with multiplicity, ignoring residues $1$ and $-1$ modulo 167. The starting pair $(339,103+172A^2)$ depends only on $p$. Both results use one move with prime 43 and a positive integer slope.

| Count | Guarantee at first label 167 | Why the threshold cannot be lowered |
| --- | --- | --- |
| At least 56 | A decomposition with first denominator $43A$ via the divisor test | A certified 337-digit prime with 55 counted factors fails every version of this test at that label. |
| At least 73 | The same construction with $H=43t^2$ | A certified 352-digit prime with 72 counted factors fails this additional requirement. |

These thresholds are sharp **for the respective tests at shift 167**. Both examples allow other shifts. The paper also gives an infinite progression with least $t=177$ when the first label can vary, and an example where changing only one label at a time traps a search among successful states. Neither example disproves the Erdős–Straus conjecture. A universal proof remains open.

## Reproduce the checks

From the repository root run the following with Python 3.10 or later. The script uses only the standard library and requires assertions to be enabled.

```sh
cd erdos-straus/initial-conditions-2026-12-15
python3 verify.py
```

Expect two certified boundary primes of 1120 and 1168 bits, the minimum $(177,167,32267)$ in the order $(t,d,Q)$, and three complete divisor lists of sizes 243, 729 and 6561. The final check constructs a 281-digit prime and verifies a move to $Q=435546587$ using exact fractions. The script checks the finite calculations in the proofs. The general arguments are in the paper and have not been formalized in Lean.

To rebuild the PDF from the same directory, use a TeX Live installation that includes Latin Modern and the AMS packages.

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The [earlier research archive](../history/README.md) records the preceding work. OpenAI Codex assisted with the derivations, drafting and verification. The date identifies this version. Novelty and priority have not been established.
