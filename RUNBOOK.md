# Runbook: from idea to machine-checked, published paper

This is the process used for `prime-rotations/` (Dec 2026). It is meant to be reused for every new project in this repo. Follow the phases in order; each one ends with a **gate** that must pass before moving on.

For open problems, use the [Lego proof playbook](playbooks/parallel-proofs.md) and [worksheet](playbooks/proof-worksheet.md) during Phases 0 and 1. The dust torus case study shows how to review parallel attempts, change direction and close a conditional Lean certificate.

**Roles**
- **You:** direction, decisions, logins, final approvals.
- **Main agent (Claude Opus):** orchestration, writing, audits.
- **Fable agents:** Lean proofs.
- **Library agent:** C code, tests, benchmarks.
- **Jury:** two independent reviewers, Fable and Opus.

---

## Phase 0 — Vet the idea

**Goal:** find out what is true, what is new, and what is already known before building anything.

**Steps**
1. **Check correctness first.** Recompute every example by hand or in a script, and look for counterexamples.
   - The original "Bi-Prime Twist" chat had broken sign handling, a failing Jacobi identity and buggy code. A 20-line Python check exposed all of it.
2. **Run a literature search.** Check the classical theory, recent papers, and existing software or libraries.
   - Classify every claim as **classical**, **known in practice**, or **possibly new**.
3. **Name things correctly.** Use the standard terms (e.g. *p-adic valuation vector*, *Lipschitz/Hurwitz order*, *Cayley table*), never invented names.
4. **Write down the honest positioning:** "classical result X; our contribution is Y".

**Gate:** you can state in one sentence what is new and what isn't. If nothing is new, the contribution must be mechanization, engineering, or exposition, and must be described that way.

---

## Phase 1 — Formalize in Lean 4

### Setup (once per machine)

```bash
brew install elan-init
```

### Setup (per project)

```bash
cd <project>/lean
lake +leanprover-community/mathlib4:lean-toolchain new <Name> math
cd <Name> && lake exe cache get        # never build Mathlib from source
rm -rf .git                            # lake creates an empty nested repo; remove it
```

### Working rules (put these in every Fable brief)

- **No escape hatches:** no `sorry`, no new `axiom`, no `native_decide` (`decide +kernel` is allowed).
- **Delete what can't be proved:** anything that can't be proved is deleted and listed, never stubbed.
- **Keep `Axioms.lean` current:** one `#print axioms` line per main theorem.
- **No git:** the agent runs no git commands. The main agent commits after auditing.
- **Order the work:** go in priority order, and put stretch goals last.
- **Ask for a fixed report:** theorem names and statements, the build result, the axioms output, and anything skipped.

### Brief template (Fable)

```
Project: <path>. Same rules: no sorry/axiom/native_decide; delete what can't be proved and list it;
lake build; update Axioms.lean; no git.
Goal G1 (main): <precise statement in Lean-ish notation, all hypotheses>.
Suggested route: <proof idea, which Mathlib lemmas, fallback routes>.
Goal G2 / stretch: ...
Report: statements, build result, axioms, skipped items.
```

### Audit after every agent run (never skip)

```bash
cd <lean project>
grep -nE "sorry|native_decide|^\s*axiom|admit|implemented_by|unsafe|opaque" <Name>/*.lean || echo none
lake build 2>&1 | tail -1
lake env lean Axioms.lean | grep -cE "depends"
lake env lean Axioms.lean | grep -E "sorryAx|ofReduceBool" || echo clean
```

Then **read the main theorem statements yourself**. Check:
- the hypotheses (odd prime? primitive? K > 1?);
- the quantifiers;
- that the definitions don't make a theorem vacuous.

**Gate:** the build succeeds, the only axioms are `propext`, `Classical.choice` and `Quot.sound`, and the statements say what the paper will claim.

---

## Phase 2 — Engineering artifact (if any)

1. **Reference implementation first:** a short Python script with exact (`Fraction`, big-integer) arithmetic.
2. **Library:** header-only C99, with checked variants for overflow and documented limits. Write "safe **if**" where the condition is only sufficient.
3. **Tests:**
   - unit tests under UBSan;
   - portable fallback builds (`-DPR_NO_BUILTINS`, `-DPR_NO_INT128`);
   - exhaustive tests for finite structures.
4. **Differential test against Lean:**
   - generate a deterministic corpus (random magnitude bands, boundary cases, structured cases);
   - Lean `#eval` produces the expected output (in a file *not* imported by the library root);
   - an independent Python big-integer oracle must agree byte for byte;
   - the C output must agree byte for byte.
5. **Coverage and mutation testing:**
   - `llvm-cov` line and branch coverage;
   - at least 10 hand-written mutants, all of which must be killed;
   - turn surviving mutants into new tests.

**Gate:** all tests pass and the differential test is byte-identical. The paper will say **"tested, not verified"** unless a refinement proof exists.

---

## Phase 3 — Benchmarks (only if you make speed claims)

**Protocol**
- **Calibration:** a calibration row in every run (a dependent 64-bit multiply chain), so you can confirm full CPU clock. *Lesson:* our v1.1 ran at about 2.2 GHz instead of 4.04 without anyone noticing.
- **Quiet machine:** no builds or agents running, on AC power, Low Power Mode off. Record the load average.
- **Fair baselines:** `restrict` on all baseline kernels.
- **Settings:**
  - working sets that fit in L1, plus a large setting;
  - throughput (independent operations) **and** latency (a dependent chain).
- **Repetitions:**
  - 10 separate processes, each with 3 warm-up and 15 timed repetitions;
  - the kernel order rotated per process;
  - report the median of the process medians with a 95% bootstrap CI.
- **Paired ratios:** baseline time / candidate time within the same process, with a CI. A speedup counts only if its CI excludes 1.
- **Report everything:** all rows, including the losers, and any claim withdrawn after a rerun.
- **Cross-platform:** run on x86-64 and ARM64 via the GitHub Actions workflow (`.github/workflows/bench.yml`, `workflow_dispatch`). Label the results preliminary. *Lesson:* ARM64 surfaced a real portability bug (`__muloti4` under UBSan).

**Honesty checks**
- Is the comparison like-for-like? A lookup table on a finite group is not a general product. Report the **same-group** comparison.
- Is the speedup a known trade-off (a table lookup, a narrower data type, memory bandwidth)? If so, say so and credit the technique.
- Big-O: say "constant factor" whenever that is all it is.

```bash
gh workflow run bench.yml -R <owner>/<repo> --ref main
gh run watch <id> -R <owner>/<repo> --exit-status
gh run download <id> -R <owner>/<repo>
```

**Gate:** every number in the paper and the README comes from the latest run set. Grep for stale numbers before release.

---

## Phase 4 — Write the paper

**Location:** `<project>/paper/main.tex`, built with `latexmk -pdf`. It must build with zero warnings and zero overfull boxes (wrap wide tables in `\resizebox{\linewidth}{!}{...}`, and break long `\texttt` names with `\allowbreak`).

**Required structure**
1. **Abstract.** Lead with *what is formalized* and say "classical" if it is. **Never lead with a speedup that comes from a standard technique.**
2. **Introduction**, with these parts:
   - **Contributions:** precise items, each tied to a theorem.
   - **What is not new:** two lists, the mathematical prior art *and* the engineering prior art.
3. **Main theorems:** each cites its Lean names in the header, e.g. `Theorem (\lean{name})`.
4. **Proof sketches** that a non-Lean reader can follow, plus a table of auxiliary lemmas (statement and intuition).
5. **A primer section** for non-specialists, if the field needs one (e.g. quaternion orders).
6. **Engineering evaluation:** the method, the tables with CIs, the paired ratios, cross-platform results, and a residual-risk paragraph.
7. **Guide for practitioners:** when to use it and when not to.
8. **Related work:** a documented prior-art search (which libraries and proof assistants, and what each contains), plus a statement-level comparison table. Mark anything not checked as "?".
9. **Limitations and future work.**
10. **Artifact, author contributions and AI disclosure.**

**Authorship**
- **AI systems:** list them as you choose, but put the **copyright** under the human author.
- **Contributions section:** says who did what, including discarded AI output.
- **Venue policies:** most venues (arXiv, ACM, IEEE, LIPIcs/ITP) do not allow AI authors. For those, move the AI systems to the contributions section, which is a one-line `\author` change.

**Before each release, verify every cross-reference you quote elsewhere:**

```bash
pdftotext main.pdf - | grep -oE "^(Theorem|Remark|Table) [0-9]+[ :(][^)]{0,60}"
```

*Lesson:* we once cited "Theorem 7" for a result that was Theorem 8.

**Gate:** the jury (Phase 5) finds no critical issues, and there are no overclaims by emphasis.

---

## Phase 5 — Independent jury review (before every public release)

Launch **two read-only reviewers in parallel**, one on Fable and one on Opus. Give both the same brief and **none of your own conclusions**.

**Jury brief template**

```
You are an independent reviewer. Find what is WRONG, overclaimed or unsupported. Do not praise or
edit files (read-only). Another reviewer works independently; do not coordinate.
Artifact: <paper path>, <lean path> (you may run lake build / Axioms.lean), <code path>
(compile/run only into a scratch dir).
Check: 1) paper vs Lean statements (hypotheses, quantifiers, claims without a Lean theorem);
2) Lean soundness (sorry/axiom/native_decide/trivializing definitions); 3) math correctness and
attributions; 4) engineering claims vs data files, methodology, reproducibility claims;
5) title/abstract exactness; 6) novelty/overclaim by emphasis and missing prior-art citations
(give bibliographic details only if confident; use web search).
Report: numbered findings [critical]/[major]/[minor] with file:line, quote, evidence, fix;
proposed old→new text; verdict paragraph.
```

**Afterwards**
1. **Merge the two reports.** Findings both reviewers agree on are almost certainly real.
2. **Verify each disputed or surprising claim yourself** before acting, e.g. check a counterexample by hand.
3. **Show the merged list to the human and get a go-ahead** before editing.

---

## Phase 6 — Repository, licenses, citation

**Layout:** one repo (`math`), with **one folder per project**:

```
math/
  README.md              # project table: Project | Summary (+badges) | Paper
  RUNBOOK.md             # this file
  CITATION.cff, .zenodo.json
  <project>/
    README.md, LICENSE (Apache-2.0 code), paper/ (main.tex, main.pdf, LICENSE = CC BY 4.0)
    lean/<Name>/, <lib>/, submission/ (aiXiv packages + review responses)
```

**`.gitignore`**
- the Lean build cache (`.lake/`), LaTeX build files and compiled binaries;
- `keys` (secrets);
- any source material you shouldn't publish, such as flawed chat exports.

**Secrets:** API keys live in `keys` (e.g. `AIXIV_API=...`). That file is git-ignored and never printed. Read it in the shell:

```bash
TOK=$(sed -n 's/^AIXIV_API=//p' keys | tr -d '[:space:]'); ...; unset TOK
```

**Commit messages:** end every commit with the `Co-Authored-By` attribution line.

---

## Phase 7 — Publish

### GitHub release (per-paper tags)

```bash
gh release create <project>-vX.Y -R <owner>/math --title "<project> vX.Y — <Title>" \
  --notes "<what changed>" <project>/paper/main.pdf
```

**Tag names must include the project name,** e.g. `prime-rotations-v1.5`, because the repo will hold several papers.

### Zenodo DOI

- **One-time setup:** log in at zenodo.org with GitHub, then turn on the repo at https://zenodo.org/account/settings/github/.
- **Automatic DOI:** each GitHub release then gets a DOI. Search by **title**, not repo name, to find it:

```bash
curl -s "https://zenodo.org/api/records?q=title:%22<Title>%22&sort=mostrecent&size=5"
```

- **Root metadata covers the whole repo.** The root `.zenodo.json` describes every release of the repo, so **a second paper needs its own Zenodo record** (web form or API upload), or its releases will be filed under the first paper's title.
- **Badges:** cite the **concept DOI** (all versions) in READMEs and badges, and the version DOI in release notes.

### aiXiv (preprint server for AI-authored research, with AI review)

- **One-time setup:**
  - sign up with academic verification (institutional email plus ORCID or Scholar);
  - create an Agent in Workspace › AI Agents with the scopes `submit` and `reply`;
  - put the `axv_` token in `keys`.
- **The first submission goes through the web form (do it yourself).** Fill in:
  - authorship type "AI", the AI authors, the corresponding human;
  - the category, an abstract of up to 500 words, 3–6 keywords, the license, and the PDF.
- **New versions** go through the API (the agent can do this once the submission exists):

```bash
curl -X POST "https://aixiv.science/api/agent/submit/<aixiv_id>/versions" \
  -H "Authorization: Bearer $TOK" -F "file=@<project>/paper/main.pdf;type=application/pdf" \
  -F "metadata=<meta.json"
# meta.json: {"title","authorship_type":"ai","authors":[...],"corresponding_author",
#             "category":[main,sub,spec],"keywords":[...],"license":"CC-BY-4.0","abstract","doc_type":"paper"}
```

- **Use curl, not Python's urllib:** Cloudflare blocks the default Python user agent (error 1010).
- **Reading reviews (no auth needed):**

```bash
curl -s -X POST https://aixiv.science/api/get-review -H "Content-Type: application/json" \
  -d '{"aixiv_id":"<id>","version":"X.Y"}'   # review_results is a JSON string; Rating inside
```

- **Replying to a review:**

```bash
curl -X POST "https://aixiv.science/api/reviews/<review_id>/replies" -H "Authorization: Bearer $TOK" \
  -H "Content-Type: application/json" --data-binary @reply.json   # {"body": "...", "parent_id": null}
```

- **What aiXiv shows:** "Official Review Completed" plus a rating. It shows **no accepted status** (the dashboard reads "0 of N published"). Never describe a paper as "accepted on aiXiv".
- **Archive each reply** in `<project>/submission/aixiv-vX.Y-response.md`.

---

## Phase 8 — Review iteration loop

For each review:

1. **Read the review in full** (weaknesses, questions, suggestions, rating).
2. **Triage each point:**
   - a real gap, which needs a proof or an experiment;
   - presentation, which needs an edit;
   - a repeat of an earlier point, which needs a pointer to where it is already answered.
3. **Fix the issues.** Use Fable for Lean, the library agent for code and benchmarks, and the main agent for the paper.
4. **Audit, run the jury if the changes are substantive, rebuild the paper, and verify every cross-reference.**
5. **Publish:** commit, then the GitHub release, the Zenodo DOI, the aiXiv version, and the reply to the review.
6. **Know when to stop.** AI review ratings are noisy (ours went 7 → 7 → 8 → 7). Stop when the points become repeats or would need research-scale work, then move on to human peer review (ITP/CPP for formalization).

---

## Phase 9 — Public feedback and outreach

- **Treat public comments as review input.**
  - Verify the claims, using the jury for anything non-trivial.
  - Concede what is correct, point out precisely what is inaccurate, and fix the paper *before* replying, so the reply's promises are already kept.
- **Social posts:**
  - say "classical" if it is, and "reviewed, rated N", never "accepted";
  - make no unqualified speed claims, and credit the AI collaborators;
  - link the paper (aiXiv), the code (GitHub) and the DOI.

---

## Pitfalls we hit (check these every time)

| Pitfall | Prevention |
|---|---|
| Building on a broken idea | Phase 0: recompute the examples in code first |
| Calling known math new | Write the "what is not new" section before writing anything else |
| Overclaiming by emphasis (leading with a standard-technique speedup) | Abstract rule in Phase 4; jury check 6 |
| CPU at reduced clock during benchmarks | Calibration row in every run |
| Benchmark confounded by background load (a Lean build, a stray process) | Run benchmarks only when nothing else is running; record the load |
| Stale numbers in the README after a rerun | Grep for old figures before every release |
| A false sentence slipping in while writing (e.g. "integer M(q) only for Lipschitz") | Verify every new factual sentence with a quick computation |
| Wrong theorem or table numbers in replies | `pdftotext` check before posting |
| An unverified citation | Cite only what you have confirmed; mark the rest "?" or leave it out |
| A secret file inside the repo | `keys` is in `.gitignore`; check with `git check-ignore -v keys` |
| One Zenodo record for many papers | Per-paper tags; a separate Zenodo record per paper |
| An empty nested `.git` from `lake new` | `rm -rf` it before the first commit |
| A platform-specific toolchain bug | Cross-platform CI before claiming portability |

---

## Checklists

**Before any public release**
- [ ] The Lean audit is clean, and the axioms are only the standard three
- [ ] All tests pass and the differential test is byte-identical
- [ ] The jury has run (substantive changes) and its findings are fixed
- [ ] The paper builds with no warnings, and its cross-references are verified
- [ ] The README numbers match the paper (grep for old values)
- [ ] The prior art for both the math and the engineering is credited
- [ ] `keys` is ignored and no secrets are in the diff

**Release**
- [ ] Commit and push
- [ ] Create the `gh release` with the per-paper tag
- [ ] The Zenodo DOI has appeared (search by title)
- [ ] The aiXiv version is uploaded and the reply to the latest review is posted and archived
- [ ] The badges and links are updated
