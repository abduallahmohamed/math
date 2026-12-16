# Erdős–Straus research history

This record follows Abduallah Mohamed's exploration with Claude and Codex from the early numerical searches to the current attempts at a proof. **The conjecture remains open.** Dates of experiments, original authorship and the date of the public import are distinct. Repository history documents the work without establishing priority.

## Claude · 4–13 December 2026

Read the [exploration notes](claude/EXPLORATION-NOTES.md) for the original experimental chronology, including the unsuccessful prediction model, all eight withdrawn claims and their corrections. The [archived draft](claude/erdos-straus/paper/draft.md) and [169 tracked files](claude/erdos-straus/) preserve the last research tree. Earlier drafts can be inspected at the individual commits below. Some results were superseded. The notes give the original status of each claim.

The public imports follow the first Codex snapshot in Git, in the original order of the seven source commits. Each retains the original author, author date and Claude coauthor credit. Each public commit has its own import date and identifier. Its project directory has **the same Git tree ID as the source**, preserving filenames, contents and modes. The original commit IDs are recorded for comparison with the source repository.

| Stage | Original date in Pacific time | Original commit | Public import | Work |
|---|---|---|---|---|
| 1 | 2026-12-12 16:06:28 | `c492bca4a9` | [2a47815d5f](https://github.com/abduallahmohamed/math/commit/2a47815d5f712cdd0cc8d9f0bebceea747170f9c) | Erdős–Straus engine, certificates, hardness model and least-modulus study |
| 2 | 2026-12-12 16:07:22 | `2fa46f4587` | [be0091eace](https://github.com/abduallahmohamed/math/commit/be0091eace928d172aa39f1e847ba6df8a5ea62e) | Erdős–Straus: first paper draft (least identity modulus, exact density, growth conjecture) |
| 3 | 2026-12-12 16:29:53 | `4f0fbb6f0a` | [386d0e2416](https://github.com/abduallahmohamed/math/commit/386d0e24167966035bc4b14bce17d3827281e09a) | Erdős–Straus: key windows at 1e13, 1e15, 1e17; draft updated with tail table |
| 4 | 2026-12-12 21:44:18 | `e973abd167` | [183238d6c9](https://github.com/abduallahmohamed/math/commit/183238d6c9a6c7b998348abf5d3bb8b8e99638c1) | Erdős–Straus: deep-tail estimator for the limit law (multilevel splitting), runs to key 30000 |
| 5 | 2026-12-13 10:44:37 | `55414b39f1` | [d747b4743f](https://github.com/abduallahmohamed/math/commit/d747b4743fafda694c9da147fb847b7c2a836e1b) | Erdős–Straus draft: deep-tail section, conjecture restated without a fixed exponent |
| 6 | 2026-12-13 10:44:44 | `f1553253e9` | [700fe847a8](https://github.com/abduallahmohamed/math/commit/700fe847a835470ed28290b8d7ad8767be046ae9) | Erdős–Straus draft: do not overstate the per-prime check of the 0.2 bound |
| 7 | 2026-12-13 11:46:42 | `c310174240` | [5923fdf093](https://github.com/abduallahmohamed/math/commit/5923fdf093adc5451d822384a717072309eb2bc2) | Add detailed exploration notes: conjectures, theorems, runs, withdrawn claims |

The source branch also contained two unrelated projects and a combined notebook. Only the Erdős–Straus material was imported. The notebook extract replaces a local machine path and private link with repository paths. Rebuildable caches and outputs that were never tracked in the original project are outside this record.

## Codex · 13 December 2026

- [Early experiments](codex/) preserve narrower searches, data, negative results and exploratory programs. These experiments were local files, so the archive does not assign them invented commit dates.
- [First public snapshot](https://github.com/abduallahmohamed/math/commit/3db00bf9dd0554656fc3943e15e735be8a3aad19) records the shift search, restricted certificates, asymptotic draft, earlier least-modulus study and Lean checks.
- [Continuing research log](../research-2026-12-13/duality.md) traces the later reductions and failed approaches. Its commands and the [runbook](../research-2026-12-13/RUN.md) describe how to reproduce the calculations.

## Codex · 14–15 December 2026

The [checkpoint](../research-2026-12-15/README.md) preserves the extended notebooks, partial Lean proofs, six-class analysis and replay instructions. The last entry treats the two progressions in class 289.

## Verify the archive

The [mapping](commits.tsv) gives the complete source and public identifiers. In a full checkout run `python3 erdos-straus/history/verify.py` from the repository root. The script checks the imported trees and their order against the recorded IDs, and compares directly with the original sources when they are available locally. This verifies the files and history. Mathematical verification requires the separate checks linked above.
