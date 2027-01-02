# The Lego proof playbook

How to use parallel agents on an open mathematical question, from the first conjecture to a closed Lean theorem. A companion to the [publication runbook](../RUNBOOK.md), extracted from the [stationary dust torus project](../pfister/).

**Start with one question. What would we accept as a proof if it pointed in the opposite direction?** We spent many rounds trying to rule out a rotating body. The decisive experiment was to try to build one that paid the very cost we thought would rule it out.

## Start the next project in one sitting

1. Copy the [worksheet](proof-worksheet.md) into the new project. Write the source question, a quantified target, and a plain-language restatement. Give the existence and impossibility directions separate rows.
2. Work backward from the final theorem. Give each block an exact input and output. Connect every input to a prior output or a stated hypothesis. Circle the first unprovided input on each path.
3. Run one quick pass per block **in dependency order**. Pass along the actual output, including any qualification. If a lemma is missing, downstream work may continue conditionally. Mark that dependency.
4. Pick the question whose answer would change the most downstream work. Send different agents a proof task, a counterexample task, and an assumption audit. Give a fourth agent the downstream theorem with the missing lemma as an explicit argument.
5. At the end of the round, write down what changed. If every candidate still needs the same unproved fact, test that fact or reverse the direction. Repeating the brief is rarely useful.

For a short session, stop here and leave the worksheet ready to resume. For an unattended run, agree on a budget, allowed tools, write boundaries, and stop conditions before launching workers.

## What changed our minds

| Question we asked | Evidence | Decision to reuse |
|---|---|---|
| Can we rule out equilibrium by tightening an upper bound? | We improved the ceiling while the required lower bound stayed open. Even a very small ceiling permits values below it. | Write the missing inequality with its direction and quantifiers. Count another upper bound only if it crosses a proved lower bound for the same object. |
| Must the positive side win on every lap? | Reflection, higher-dimensional lifts, circulation and stress balance exposed cancellation terms. The sign of the full expression remained open. | Translate the tug-of-war picture into an identity. Check what equality permits. Keep the time spent on each segment and the neighboring paths. |
| Does the obstruction apply to every possible body? | In a disk of rotating labels the turn vector vanishes only at the center. An injective derivative preserves that fact. There is no closed curve of stopped motion around the cell. | Draw the simplest allowed geometry that lacks the premise. Retire a proposed universal implication even if the conditional lemma remains interesting. |
| Could a thin ring pay its gravitational cost? | The trial ring's leading rotational contribution matched the leading cost in the weak-field comparison. A stronger leading constant was a poor bet. | Try to saturate an inequality. Compute the residual of that candidate, then ask which equation would correct it exactly. |
| Could an approximate ring become an exact solution? | The cylinder had a translation mode. Centering and a spin variable gave a usable inverse. | Identify the symmetry before inverting. First solve the Newtonian problem at small positive thickness. Fix that thickness before turning on relativistic strength. |
| Can one solution be smooth at every order? | Separate existence results at different regularities could give different witnesses. | Compare the same root at orders 4, 5 and 6. Allow the motion variables to vary independently, solve for the field, and prove agreement back on the motion graph. Translate labels to recover the physical force, including the field response. |

**Two different block sixes.** The early impossibility plan asked for a sign or strain inequality. That question did not get proved. Block 6 of the later existence plan removes the gauge term. Give plans separate identifiers such as `exclusion/6` and `construction/6`. Otherwise a green check can migrate to a different claim.

**Scope changed the answer.** The [paper’s final section](../pfister/ring-proof/ring.tex) explains why a circulating torus answers the broad existence question while leaving the restricted circular problem separate. The motion graph tied position, velocity and acceleration to one path. Prime rotations measured turns separately. The [audit](../pfister/lean/Audit.lean) checks those diagnostics too. A shared audit does not make every result a dependency of the main theorem.

## The eight blocks we actually closed

Read the middle column as an interface. The full [dependency ledger](../pfister/lean/README.md) records the finer steps. Some blocks are implications used later, so numbering is not a strict build order.

| Block | Input → output | Plain meaning |
|---|---|---|
| 1 · [Motion](../pfister/lean/Ring/Laps.lean) | Label disk, clock and star conditions → projected laps | Say precisely what it means for a particle to go around. |
| 2 · [Force](../pfister/lean/Ring/ThinC1.lean) | Moving shape and weight → controlled force and derivative in the thin limit | When a grain moves, the field changes too. |
| 3 · [Inverse](../pfister/lean/Ring/LinearInverse.lean) | Symmetry, centering and spin → invertible linearized balance | Remove the freedom to slide the whole ring. |
| 4 · [Newtonian root](../pfister/lean/Ring/NewtonSmooth.lean) | Thin limit and inverse → smooth positive-spin equilibrium | Build a ring in the simpler gravity theory. |
| 5 · [Coupled branch](../pfister/lean/Ring/ModelEstimates.lean) | Common root, field solve and force comparisons → estimates for smoothness at positive strength | Keep the same ring while switching on relativity. |
| 6 · [Gauge](../pfister/lean/Ring/AutomaticGauge.lean) | Conservation, decay and reduced equations → vanishing gauge | Check that the coordinate choice introduced no extra force. |
| 7 · [Physical solution](../pfister/lean/Ring/CompleteFlow.lean) | Compatible metric and dust motion → global fields and complete dust paths | Check the edge, the axis, infinity and the whole lifetime of each grain. |
| 8 · [Closure](../pfister/lean/Ring/Existence.lean) | Discharged force obligation and certificate → one star | Supply the last missing argument and check the exact conclusion. |

Each link is an entry point. For example, the [certificate](../pfister/lean/Ring/FreeForceCertificate.lean) once required `FreeForceStep`. Proving that implication was useful because it specified the entire remaining task. Closure came only when `free_force_step` supplied that argument. See [the final source](../pfister/lean/Ring/Existence.lean).

## How to run the agents

**One coordinator owns the target and ledger.** Workers own disjoint files. A reviewer reads the original statement independently. Only the coordinator merges changes to shared definitions, imports and audit lists. If a worker needs a stronger premise, record a new obligation and identify who can supply it.

| Lane | Give the agent | Require back |
|---|---|---|
| Forward proof | One exact lemma and permitted facts | Derivation, first unsupported line, and a test case |
| Adversarial | Same target, fresh context | Boundary case, symmetry, scaling or explicit counterexample satisfying all premises |
| Downstream | Target plus a hypothetical interface | Conditional theorem and weakest input actually used |
| Formalization | Pinned checkout, owned module, compiled imports | Exact declaration, command, result and unresolved dependencies |
| Review | Original question, candidate and definitions | First failed implication or a scoped pass, with evidence |

Start later blocks as soon as their interfaces stabilize. While a force estimate is open, the gauge argument, trajectory construction, axis checks and final conditional certificate can proceed. Keep hypothetical lemmas as explicit arguments in Lean. When the interface changes, revisit all consumers. Rebuild against the merged tree.

### A real 100-run round

For the particular round asking whether a symmetry-breaking force implied a positive quantity G on **every** regular lap, the saved records contain 100 distinct IDs across five model labels, 20 each. The manager brief allocated ten IDs per batch with up to three active workers per manager. Distinct IDs do not establish independent mathematical evidence.

| Worker verdict | Initial count | After review |
|---|---:|---:|
| Obstruction to the attempted derivation | 76 | 76 |
| Conditional on more assumptions | 18 | 18 |
| Inconclusive | 5 | 6 |
| Candidate for the requested result | 1 | 0 |

Run 068 found a negative second variation of proper time for a nontrivial angular perturbation with fixed endpoints. The missing line was an implication from that derivative to the sign of G. The reviewer preserved the calculation and changed the verdict. **No proof of the requested sign emerged.** These counts describe one exploratory batch, not the formalization as a whole.

For the next problem, begin with a small diverse batch. Expand only if fresh methods are changing the ledger. Cluster replies by the first unsupported inference. Give each cluster a single test. Preserve the original verdict beside the reviewed one. Stop spending on a route when the next batch can only repeat the same inference. Never infer impossibility from a failed search.

## Checks that changed confidence

1. **Break the calculation on purpose.** Run `python3 pfister/ring-proof/force_check.py` from the repository root with NumPy and SciPy. It compares direct kernel differentiation with a Poisson harmonic calculation at 20 samples. The fine-grid maximum discrepancy was about 3.8 × 10⁻¹⁴. Omitting the changing source raised it to about 2.08. This detects a missing term. A sampled test cannot prove a uniform estimate.
2. **Review the statement independently.** Compare the informal theorem against [the field equations](../pfister/lean/Ring/Field.lean) and [the target](../pfister/lean/Ring/Target.lean). Check support, positivity, regularity and quantifier order. Our [review](../pfister/lean/target-review.md) flagged the need to connect a coefficient to the actual [ADM surface integral](../pfister/lean/Ring/AdmFlux.lean).
3. **Test the final application.** Require a closed use such as `example : Dust.StationaryDustTorus := Dust.Spectral.Spatial.stationary_dust_torus`. Inspect the definitions too. Lean can prove a precisely stated weaker theorem.
4. **Reproduce.** Follow the [build instructions](../pfister/README.md#reproduce) in an isolated checkout. Check full module coverage, warnings, forbidden shortcuts, the audit parser’s negative tests and the final axiom report. This project allowed only propext, Classical.choice and Quot.sound. Record the commit and logs. Counts measure coverage, not truth.
5. **Separate the public claims.** Distinguish an internal proof, machine checking, independent statement review, external review, publication and a problem index marking a result solved. Report each from its own evidence. Publish only with authorization and exclude credentials, raw chats and unrelated files.

## What we would change next time

- Start the constructive challenge at the first repeated one-sided bound. Keep someone trying to realize equality throughout the exclusion search.
- Write the final Lean proposition before scaling the search. Test that empty matter, a zero parameter and a different witness at each regularity cannot pass it.
- Keep the easy explanation beside the exact lemma. Ask “what if both sides balance?” and then require an equation. An analogy earns its place when it suggests a falsifiable test.
- End every handoff with the smallest missing statement and the command that would check its solution. A new agent should be able to resume without the chat.
