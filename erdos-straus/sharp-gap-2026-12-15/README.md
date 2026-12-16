# A sharp gap above multiples of the input in an Erdős–Straus parametrization

[Abduallah Mohamed](https://orcid.org/0000-0002-6074-6010) · 15 December 2026 · Preprint

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25270345.svg)](https://doi.org/10.5281/zenodo.25270345)

Cite [this version on Zenodo](https://doi.org/10.5281/zenodo.25270346). The paper, LaTeX source and Lean proof in this deposit are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Three-page paper](paper.pdf) · [Lean proof](RowGap.lean) · [LaTeX source](paper.tex)

For positive integers with $p\equiv1\pmod4$, $A+B=CQ$ and $4ABD=pQ+1$, the sum cannot land just above a positive multiple of $p$. For every integer $k\ge1$,

$$
A+B\ge kp\quad\Longrightarrow\quad A+B-kp\ge4kCD+3(C+k).
$$

At $p=29$ and $(A,B,C,D,Q)=(4,39,1,2,43)$ the gap above $p$ is exactly 14. The theorem constrains rows that already exist. The Erdős–Straus conjecture remains open.

## Formal scope

| Lean theorem | Verified conclusion |
| --- | --- |
| `RowGap.gap` | The inequality above. |
| `RowGap.sharpness` | For each positive $C,k$ there is an equality example at $D=2$ and $p=8C(3k+1)-3$. The constructed integer need not be prime. |
| `RowGap.excludes_sum` | If $CD\ge3$, then $2p+25$ does not divide $A+B$. |

The paper gives additional arguments for the possible differences, the minimum at $D=13$ and the exclusion for $p\equiv1\pmod8$. Those refinements are outside the Lean file. The [separate note on shift 167](../initial-conditions-2026-12-15/) uses different hypotheses and a Python verifier.

## Reproduce

Use the pinned Lean and Mathlib environment in this repository with its dependencies installed. From the repository root run

```sh
cd prime-rotations/lean/PrimeRotations
LEAN_NUM_THREADS=1 lake env lean -j1 ../../../erdos-straus/sharp-gap-2026-12-15/RowGap.lean
```

The file prints all three signatures and their axiom dependencies. Each reported only `propext`, `Classical.choice` and `Quot.sound` on Lean 4.37.0-rc2. To rebuild the paper, run the following from the directory containing `paper.tex` with TeX Live installed.

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

## AI assistance

OpenAI GPT (Codex) assisted with exploration, drafting and Lean formalization. Anthropic Claude assisted with the [earlier Erdős–Straus investigations](../history/README.md) that informed this work.

The date identifies this version. Novelty and priority have not been established.
