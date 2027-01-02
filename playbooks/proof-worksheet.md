# Proof worksheet for a new problem

Copy this file into the project. The [playbook](parallel-proofs.md) gives a worked example. Replace the sample IDs and delete unused rows.

## Question and scope

- Source, exact question and date checked —
- Plain-language version —
- Objects, domains, boundary conditions and conventions —
- Quantified statement and Lean declaration —
- What a positive witness must satisfy —
- What a negative result must exclude —
- Restricted variants and claims left outside the target —
- Smallest degenerate example that must fail —
- Budget, allowed tools, concurrency, write boundaries and stop conditions —

## Dependency ledger

Use one plan ID per strategy and never recycle an ID for a changed claim. Mark work as open, conditional, candidate, refuted, checked or retired. Record whether a check was analytical, numerical or formal. Reserve “closed” for the final claim after scope and dependency checks.

| ID | Exact inputs and providers | Output and consumer | Plain meaning | Owner and file | State and evidence | Next falsifiable test |
|---|---|---|---|---|---|---|
| exclusion/1 | | | | | open | |
| construction/1 | | | | | open | |
| final/1 | | | | | open | |

Before launching a batch, check whether two versions of a symbol refer to the same object, parameter, norm, regularity and neighborhood. Write the quantifiers in order. Record any dependence of a small parameter on an earlier choice.

## Copyable briefs

### First pass

> Read the target and exactly one block. List its inputs and output, then make one short attempt. Return either a derivation or the first missing inference. State the smallest lemma that would supply it. Explain the step in one plain sentence. Do not silently strengthen assumptions.

### Independent exploration

> Work on [ID] using [distinct method] in fresh context. Use only [allowed facts and tools]. Spend at most [budget]. Do not delegate. Write only [assigned path]. Test the equality case and a limiting case. Return the exact claim reached, its proof or counterexample, every additional premise, the first gap and one way to falsify your result. Keep a conditional result conditional.

### Downstream Lean work

> Own [module] and import [compiled dependencies]. Prove [output] with [open interface] as an explicit argument. Use no placeholders, custom axioms or hidden instances supplying the conclusion. Report the declaration, file, strict build command, output and the weakest interface used. Coordinate changes to shared definitions before editing them.

### Independent review

> Compare [candidate] directly with [original target]. Reconstruct the implication without relying on the author's verdict. Check signs, quantifiers, limiting operations, boundary terms and witness identity. Try an empty or degenerate witness. Identify the first invalid line, or state exactly what passed and what you did not verify. Work read-only.

## Per-attempt return

```text
Plan / block / run ID / method / source revision
Claim actually established
Inputs used and additional assumptions
Derivation or counterexample
First unsupported step
Test and result
Worker verdict
Reviewer verdict and reason
Artifact and reproduction command
```

## Coordinator checkpoint

- Closed since the previous checkpoint, with evidence —
- Common first gap after grouping equivalent attempts —
- Strongest counterexample or equality case —
- Continue, split, reverse or retire, and why —
- Newly invalidated dependent blocks —
- Independent work that can start now —
- Next exact lemma, owner, files, command and budget remaining —

## Release gate

- [ ] Another reader matched the theorem and definitions to the source question.
- [ ] The same witness satisfies every required property simultaneously.
- [ ] Every conditional input is discharged or is explicitly part of the source question.
- [ ] Sanity tests include a deliberately wrong control and have stated limits.
- [ ] If formalized, the closed application compiles and isolated rebuild, module coverage, placeholder scan and axiom audit pass.
- [ ] The paper states which claims are formalized and which remain separate.
- [ ] Public materials contain only approved files, with reproducible commands and a pinned revision.
- [ ] Publication authorization and external status are recorded separately.
