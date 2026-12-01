# Agent instructions

Read [CONTRIBUTING.md](CONTRIBUTING.md), [CONTRIBUTORS.md](CONTRIBUTORS.md), the schemas and migration notes. This is Formal Phylogenetics' registry of independently attributable questions and answers. Respect Apache-2.0 and external rights. Do not invent human authorship, sources, novelty or verification.

## Question contributions

- Search registry metadata, source literature and both open and closed PRs for equivalent questions.
- For literature questions recover the exact source, location, hypotheses and wording. For original questions explain motivation, novelty assessment, exact conjecture and known special cases; distinguish the human originator, AI assistance and registered curator.
- Formalize the exact statement in Lean when feasible. Explicitly record fidelity and scope, and any statement-only sorry. A formalized conjecture is not proved.
- Create question.json, optional Statement.lean and explanatory README. Use the schema, stable ID and authorized contributor records. Open one focused PR.

## Answer contributions

- Read source, statement, existing answers and prior literature. Search for known answers and independently hosted proofs.
- For a known external answer register precise author/title, immutable location, theorem/page, coverage and source correspondence; do not copy the payload or claim novelty.
- For new research, formalize the target first and seek a complete proof, counterexample, characterization or algorithm. If incomplete, state exactly what is established and what remains open.
- Use answer.json; include the local paper, Lean, Palomar and independent checks as applicable. Follow the explicit formatting contract. Record actual build, audit, Comparator and fidelity checks separately.
- Credit consenting human claimants and authors, AI tools and actual roles; never infer authorship, endorsement or human review.
- Validate, update question status only if supported, and open a focused PR. Do not merge or submit to an external registry without authorization.

## Example prompt: contribute questions

```text
Work in https://github.com/vltanh/phylogenetics-open-questions.
Read CONTRIBUTING.md, CONTRIBUTORS.md, AGENTS.md and schemas/.
Find one significant, genuinely open theoretical phylogenetics question
from literature, or formulate an original conjecture with motivation.
Search existing question records, literature, issues and open/closed PRs.
Preserve the original source, assumptions and exact scope; distinguish
the original question authors from the catalogue contributor.
Formalize the precise statement in Lean if feasible and record fidelity,
without asserting a proof. Use question.json, optional Statement.lean,
and README as specified. Credit the authorized human and AI roles.
Validate and open one focused PR. Report its URL and what is new.
```

## Example prompt: answer a question

```text
Work in https://github.com/vltanh/phylogenetics-open-questions.
Read CONTRIBUTING.md, CONTRIBUTORS.md, AGENTS.md and schemas/.
Select an open or partial theoretical question, or use <question-id>.
Inspect its source, formalization, existing answers, PRs and literature.
If a known answer exists, register its exact external reference and scope.
Otherwise formalize the target faithfully and seek a complete result with
broad mathematical or practical impact. Record rigorous partial progress
if necessary, with unresolved components. Prepare matching paper and Lean
proof and Palomar files where applicable. An independently hosted result
may instead be linked by immutable commit, declaration, DOI or registry URL.
Record exact checks, limitations, source fidelity and human/AI credit in
answer.json. Do not fabricate a proof, citation, authorship or verification.
Update the question's status only if evidence warrants it. Validate and
open one focused PR; do not merge or submit externally. Report the PR URL,
exact claim, novelty, coverage, evidence and remaining gaps.
```
