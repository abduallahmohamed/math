# Erdős–Straus checkpoint · 15 December 2026

**Paused after the 20:56 Pacific entry. The conjecture remains open.** Start at the end of the [initial conditions notebook](initial-condition.md), under “Neighbor test resolved on the first label.” The last paragraph gives the stopping test for the next attempt. Earlier entries include superseded proposals.

## Where to resume

For a prime $p$ in the branch under study, choose positive $f,Q$ both congruent to 3 modulo 4. Write

$$
N=(p+f)/4,\qquad M=(pQ+1)/4,\qquad H=(fQ-1)/4.
$$

A hit means $H\mid N^2$. Since $M=QN-H$, the denominators $(N,NM/H,pM)$ then give a decomposition of $4/p$. The missing implication is that a suitable pair must exist. A rule starting from an assumed hit cannot establish that implication.

The last calculation concerns two progressions in the class $289\pmod{840}$, labelled 46 and 17 in [the checker](partial_split.py). Here $p=170R-1$ with $R$ prime. The first-label restriction $f\mid R-1$ or $f\mid R+1$ can fail on the simultaneous-prime model, conditional on Dickson’s conjecture. The two numerical controls each have first-label hits, so neither is an example of that conditional failure.

**Next question.** Can the same divisors also fail as second labels $Q$? In the model, after the small divisors, use

$$
Q=e(R-\varepsilon)/h,\qquad (\varepsilon,h)\in\{(1,132),(-1,2)\},\qquad e\mid h\text{ odd}.
$$

1. Set $L=170h/e$ and $A=170\varepsilon-1$. Then $4M=LQ^2+AQ+1$. Check $A^2-4L$ for every eligible choice. Stop at the first forced factorization and examine its divisors.
2. Otherwise check simultaneous local admissibility with the 55 linear forms in `partial_split.py`, function `neighbors`. Dickson alone does not give simultaneous prime values of quadratics.
3. If all these misses are compatible, set aside this restriction. Return to finding a choice depending on $p$ that forces a hit without presupposing one.

## What the evidence establishes

- **Elementary proofs in the notebook.** For $p=2BR-1$ with every prime factor of $B$ congruent to 1 modulo 4 and $R>B^2$ an odd prime, every hit with $0<f<p$ has $R\nmid NM$. This excludes a source of factors. It does not supply a hit.
- **Sharp bound in the notebook.** When the test $A(1)$ fails, a successful primitive pair with $a\mid p+1$ satisfies $p+1\ge a(16a+2)$. Equality occurs at $p=409$, $a=5$, $(f,Q)=(11,191)$. This proof has not been formalized in Lean. The [Lean-verified family 2 inequality](../sharp-gap-2026-12-15/) is a separate result.
- **Finite checks.** The [saved output](partial_split.log) records the two 55-form checks and controls. The [six-class table](mordell.html) records coverage by specific formulas. A remaining residue is a gap in that catalogue. It need not be a counterexample.

## Reproduce the checkpoint

From the repository root, use Python 3.10 or later with SymPy installed and assertions enabled.

```sh
sh erdos-straus/research-2026-12-15/verify.sh
python3 erdos-straus/history/verify.py
```

The first command compares six outputs byte for byte with their logs, including positive and negative controls. The second checks the seven archived source revisions. The checkpoint preserves earlier exploratory scripts, logs and Lean files. These commands do not repeat the large historical searches or rebuild Lean.

For context see the [earlier attempts and corrections](duality.md), [graph notes](exit-graph-notes.md), [analytic draft](growing-shifts.md), [shift 167 paper](../initial-conditions-2026-12-15/) and [research history](../history/README.md).
