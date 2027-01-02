# math

Mathematical research by Abduallah Mohamed ([abduallahmohamed.com](https://abduallahmohamed.com)). Each project lives in its own folder.

| Project | Summary | Paper |
|---|---|---|
| [Pfister problem](pfister/) | **Stationary dust tori with meridional circulation.** Existence in the circulating toroidal class, with a Lean 4 proof. | [Paper](pfister/ring-proof/ring.pdf) · [Lean](pfister/lean/) |
| [`prime-rotations/`](prime-rotations/) | **Rational Rotations Have Prime Factors.** A machine-checked (Lean 4 + Mathlib) proof that every rational 3D rotation is a product of prime rotations, unique up to units for odd primes, plus a tested exact-rotation C99 library and benchmarks.<br><br>[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24818839.svg)](https://doi.org/10.5281/zenodo.24818839) [![aiXiv](https://img.shields.io/badge/aiXiv-261204.000002-blue)](https://aixiv.science/abs/aixiv.261204.000002) | [PDF](prime-rotations/paper/main.pdf) |
| [`erdos-straus/divisor-gaps-2026-12-31/`](erdos-straus/divisor-gaps-2026-12-31/) | **Sharp divisor gaps, equality orbits and exceptional counts in Type I Erdős–Straus decompositions.** A classification of equality cases, two sharp bounds and three counting results verified in Lean 4. | [PDF](erdos-straus/divisor-gaps-2026-12-31/paper.pdf) · [Lean proofs](erdos-straus/divisor-gaps-2026-12-31/lean/) |
| [`erdos-straus/`](erdos-straus/) | **A sharp gap above multiples of the input in an Erdős–Straus parametrization.** Lean 4 verifies the gap, equality construction and a divisibility exclusion. The conjecture remains open. [Research checkpoint](erdos-straus/research-2026-12-15/)<br><br>[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25270345.svg)](https://doi.org/10.5281/zenodo.25270345) | [PDF](erdos-straus/sharp-gap-2026-12-15/paper.pdf) · [Lean proof](erdos-straus/sharp-gap-2026-12-15/RowGap.lean) |

[Parallel proof playbook](playbooks/parallel-proofs.md) · [Copyable worksheet and agent briefs](playbooks/proof-worksheet.md)

See each project for any applicable license.

**Process:** every project follows [RUNBOOK.md](RUNBOOK.md), which covers vetting the idea, Lean formalization, the tested library, benchmarks, the paper, independent review and publishing (GitHub, Zenodo, aiXiv).
