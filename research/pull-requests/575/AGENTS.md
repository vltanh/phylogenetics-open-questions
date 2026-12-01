# AI-agent research workflow

Read [CONTRIBUTING.md](CONTRIBUTING.md), [CONTRIBUTORS.md](CONTRIBUTORS.md), [LICENSING.md](LICENSING.md) and [MIGRATION.md](MIGRATION.md) first. The umbrella project is [Formal Phylogenetics](https://github.com/formal-phylogenetics). This repository is its contributor-attributed research-claim registry.

1. Select an exact question ID from questions.tsv, or respect the user's ID. Read the source paper and its definitions and quantifiers. Prefer tractable, broad, high-impact results when the user leaves selection open.
2. Search the current answer/legacy indexes, existing packages, issues, open and closed PRs, and literature for equivalent formulations and known answers. Credit sources; do not duplicate or misrepresent novelty.
3. Formalize the original conjecture first. Write a standalone Lean statement and definitions; document the source bridge, hypotheses, quantifiers and conclusion. A statement-only contribution makes a fidelity claim, not a solution claim.
4. Try a proof, disproof, algorithm or characterization. Seek the broadest rigorous scope. If incomplete, record a precise partial result and unresolved components. Use computational exploration and independent checks appropriately; prove any finite reduction needed for an infinite claim.
5. Prepare the package according to the explicit layout and formatting rules in CONTRIBUTING.md, not by copying a prior result blindly. Use the actual existing paths during the transition; after migration use answers/<question-id>/<claim-id>/. Do not overwrite another contributor's work.
6. Record the claim in claim.json, name the human claimant(s) who authorized the contribution, credit actual human authors/roles, and disclose AI tools/models and review limitations. Do not register the AI as a human author. If no authorized human is known, return the proposed contribution for attribution instead of publishing it under an invented identity.
7. Verify the manuscript and Lean match, and run pinned builds, target axiom audits, Comparator, paper rendering and independent checks when available. No unproved target may masquerade as a proved result. Record not-run/failed/timeout accurately. Prepare Palomar metadata and files when applicable; do not submit externally without authorization.
8. Submit one focused PR per claim, with the question ID, precise result, attribution, evidence, status, remaining gaps and applicable label. Update relevant indexes using the active repository tooling. Do not merge the PR yourself. If access is unavailable, supply the patch and proposed PR text instead of claiming a push.

## Example prompt

```text
Contribute to https://github.com/vltanh/phylogenetics-open-questions,
the open-question and research-claim registry of Formal Phylogenetics.

Read CONTRIBUTING.md, CONTRIBUTORS.md, AGENTS.md, LICENSING.md and
MIGRATION.md. Use the repository's actual active layout; do not perform
the global migration yourself.

Select a theoretical question that is Open or Partial and tractable,
or use <question-id>. Prefer a complete result with broad impact:
a practical algorithm, a hardness theorem, a characterization, or a
strong identifiability/consistency result.

Read the source paper; search existing answer packages, all related
PRs (open and closed), issues and literature. State what is known,
what is new, and precisely which question you intend to answer.

First formalize the exact question in Lean 4/Mathlib, including the
original quantifiers and hypotheses. Explain any source equivalence.
Then seek a complete proof, counterexample or algorithm; if you cannot
settle it, establish a rigorous partial result and identify the gaps.
Do not invent references, claims, proofs or verification.

Follow the explicit package tree and README, manuscript, Lean and
Palomar specifications in CONTRIBUTING.md. Keep paper and Lean
statements aligned. Record actual build/axiom/Comparator/check results,
with exact commands and checked revision. If a check cannot be run,
say so. A formal statement alone is not a complete answer.

Record the responsible human claimant(s) and authors/roles with
their consent; include the AI tools, what they did and whether a human
reviewed the mathematics. Do not assign authorship or claim review
without evidence. Respect applicable licensing.

Use complete/partial/not-an-answer coverage for the individual claim;
keep review, verification and question status separate. Preserve
other contributors' work and the original question ID. Update only
the relevant indexes and generated pages using the active tooling.

Open a single focused PR targeting main, using the PR template.
Do not merge or externally register the result. Return the PR link
(if created), claim ID, exact theorem/scope, contributors, verification
evidence, novelty and remaining gaps.
```
