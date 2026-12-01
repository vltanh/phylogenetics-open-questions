# Contributing to Formal Phylogenetics

We welcome contributions from researchers, students, and AI-assisted teams. Our aim is a traceable, reviewable record of theoretical questions and answers, not merely a list of purported solutions. Contributions may be small or substantial: a faithful Lean statement, a literature correction, a proof or counterexample, an algorithm and its guarantees, an intermediate lemma, a reproducibility check, or an audit of previous work.

Please [cite the project](CITATION.cff) if it informs your research, and credit the source paper and any specific results you build on.

## 1. Choose a question and coordinate

1. Read [questions.tsv](questions.tsv); filter `kind = theoretical` for theoretical research. Record the exact question ID, wording, source paper, and location in that paper. Read the paper's surrounding definitions and assumptions.
2. Find its home in [questions/directories.tsv](questions/directories.tsv), [drafts.tsv](drafts.tsv) (including `Settles` and `Advances`), and [the PR-to-question map](research/pull-requests/question-paths.tsv). Search both [open and closed pull requests](https://github.com/vltanh/phylogenetics-open-questions/pulls?q=is%3Apr) and [issues](https://github.com/vltanh/phylogenetics-open-questions/issues?q=is%3Aissue) for the ID and related topics. Read the existing papers, Lean statements, and unresolved gaps.
3. Search the literature for equivalent formulations, earlier proofs, disproofs and partial results. Prefer the original paper and primary sources; record stable links/DOIs and what each source actually establishes.
4. If useful, open an issue titled `[question-id] Proposed contribution` or comment on the existing issue/PR with the intended scope and approach. This is coordination, not an exclusive reservation. Small fixes need not start with an issue.

Do not duplicate an existing package or silently overwrite its work. Extend the existing question home or coordinate with the maintainers on an alternative approach. If proposing a new question, include a precise mathematical statement, provenance, and rationale; coordinate its catalogue ID before adding a row.

## 2. Choose the contribution type

| Type | Minimum deliverable |
| --- | --- |
| Statement / formalization only | Faithful mathematical statement and Lean definitions/theorem target, with explicit assumptions and source correspondence. No solution claim. |
| Complete answer | Self-contained proof, counterexample, or algorithm with the required correctness/complexity guarantee, covering every component of the original question. |
| Partial answer | Precise proved scope, supporting evidence, and an explicit list of remaining gaps. |
| Literature answer | Exact theorem, citation, hypotheses, and a proof or explanation of how it answers the question; distinguish new work from the published result. |
| Audit / correction | Exact claim, revision, or declaration examined; reproducible evidence, implications, and proposed correction. |

An answer can also be a useful negative result. An experiment or finite enumeration is not a proof of an unbounded claim unless there is a justified reduction to that finite set.

## 3. Structure the research package

Use [fischer2025-perfect.3-fixing-taxon-extremum](drafts/fischer2025-perfect.3-fixing-taxon-extremum/) as a reference, adapting it to the problem. One primary question has one draft home; put extensions and alternative approaches inside that home. If the question only has a generated catalogue page, create a research package under `drafts/<question-id>-<short-topic>/`, not in a generated `questions/` page.

```text
drafts/<question-id>-<short-topic>/
  README.md                 question, result, status, credits, reproduction
  docs/
    paper.tex               self-contained manuscript and references
    paper.pdf               rendered manuscript, when available
    AUDIT.md                scope, assumptions, checks, remaining gaps
  lean/
    lean-toolchain          pinned toolchain
    lakefile.toml           pinned dependencies/project configuration
    lake-manifest.json      dependency lockfile, when generated
    <Module>/               definitions, lemmas, proof
    scripts/                axiom audit / statement correspondence checks
    palomar/<Module>/       Challenge.lean, Solution.lean,
                            comparator.json, formalization.yaml
  checks/                   independent scripts, small fixtures, certificates
```

This is the recommended full-answer layout, not a barrier to contributing statements, literature notes or corrections. Include applicable files only; explain missing deliverables rather than adding empty or misleading placeholders.

The README should link to the source question, state the exact theorem or counterexample and its scope, explain the argument, identify related work, list the paper-to-Lean correspondence, give reproducible commands and report the actual verification and authorship/automation status. The manuscript should explain why the result matters, precisely distinguish novelty from prior work, and state any algorithm's inputs, outputs, assumptions and complexity. Document the provenance, version and license of external code and data; do not copy source papers without permission.

## 4. Formalize and verify

- Start with the original question's quantifiers, model, definitions, admissible instances and requested conclusion. Use a standalone Lean target with Mathlib and necessary definitions. Explain any equivalent reformulation or abstraction with a source bridge; do not hide an unproved biological or combinatorial assumption in a definition or hypothesis.
- For a complete answer, align the manuscript and Lean theorem statements exactly; map all substantive results to declarations, and explicitly identify anything not formalized. For partial results, specify the restriction and what remains open.
- Pin Lean and dependencies. Use `lake build` and a target axiom audit when the environment permits. A proved target must not depend on `sorryAx`, fabricated axioms, an admitted target, or an unproved lemma presented as proved. Report the actual axioms (the reference package uses `propext`, `Classical.choice`, `Quot.sound`).
- If preparing Palomar, follow the reference package: a Challenge with the exact statements, a separate Solution proving them without assuming the Challenge's admitted statements, a Comparator configuration, and accurate formalization metadata. The Challenge's deliberate statement placeholders are allowed; the Solution and proof dependencies must not rely on them. Check definition synchronization and Comparator when possible. Preparing a package is not submitting or registering it; obtain authorization before any external submission.
- Independently test algorithms, constructions and computational certificates where useful. Document exact commands, dependencies, inputs, seeds, output and the bounds of the check. A counterexample must satisfy the original assumptions. Do not label a finite check as an unrestricted proof.

Typical commands, run from the draft directory (adapt names and commands to your actual project):

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
# If these scripts/configuration exist:
python3 scripts/sync_challenge_defs.py --check
# lake env lake comparator --config=palomar/<Module>/comparator.json
cd ..
# python3 checks/verify.py
# (cd docs && latexmk -pdf paper.tex)
```

Record successes, failures, timeouts and checks not run. If Lean cannot be run, submit the draft with an explicit uncompiled status and the exact commands for a reviewer; never report an unrun build, axiom audit, or Comparator as passing. Mechanical proof checking verifies the formal statement, not automatically its correspondence to the original paper, novelty, or human review.

## 5. Classify the result and update the index

Keep the catalogue question status distinct from draft/PR review and mechanical verification.

| Question status | Meaning |
| --- | --- |
| Open | No established answer to the question; a statement-only contribution does not change this. |
| Partial | A case, bound, model, or component is answered; at least one part remains open. |
| Claimed | A proposed complete answer to the original question, including an unpublished result. This is not necessarily peer-reviewed or mechanically verified. |
| Solved | A verified published result answers the original question in full, as defined by the repository. |

Preserve stronger existing evidence when adding a new contribution; do not downgrade another result merely because your own draft is partial. A draft can be complete and verified in a narrower scope while the original compound question remains Partial.

For answer packages, make scoped, consistent edits to [drafts.tsv](drafts.tsv) (including `Directory`, `Question`, `Settles`, `Advances`, `Review`, Lean declarations and `Scope of verification`) and [questions.tsv](questions.tsv) when appropriate. Use `Settles` only for questions the result purports to answer in full, and `Advances` for meaningful partial progress. Statement-only contributions must not be indexed as settling a question. Record the actual verification level; use the existing vocabulary (e.g. Verified, Partial, Source-reviewed (uncompiled), Draft (uncompiled)) as appropriate and explain its scope. Do not invent evidence or treat a PR label as verification.

Regenerate and check the question-directory index after relevant table edits:

```sh
python3 tools/scripts/sync_question_directories.py
python3 tools/scripts/sync_question_directories.py --check
```

Run any other relevant package-specific CI checks. Review the diff, keep unrelated catalogue changes out, and avoid editing generated statistics or PR inventories manually unless the maintainer requests it.

## 6. Submit a pull request

Fork the repository if you do not have write access. Make a topic branch from current `main`, commit the scoped changes, and open a PR targeting `main`. Use a title such as `[Claimed] <question-id>: <result>`, `[Partial] <question-id>: <scope>`, `[Literature] <question-id>: <citation>`, `[Formalization] <question-id>: <statement>`, or `[Audit] <question-id>: <finding>`.

Use the [PR checklist](.github/pull_request_template.md). Link related issues/PRs, cite the source, and explain the exact result, novelty, formalization coverage, tests, gaps, credits and any intended status change. Request existing labels such as `Claimed`, `Partial` or `Literature` when applicable; maintainers can apply them if you lack permissions. Do not apply Claimed to a statement-only contribution or to an incomplete answer.

Keep authorship and AI involvement transparent: state who directed, researched, wrote, formalized, reviewed, and ran checks, naming tools/models when known. Distinguish AI-generated content, human checking, and machine verification. Never claim a person reviewed work without their confirmation. Submit only material you have the right to contribute under the repository's [Apache-2.0 license](docs/LICENSE); observe the attribution and licensing requirements of reused material.

Maintainers review scope, prior work, statement fidelity, correctness, reproduction and status before merging. Be prepared to revise. A merged PR or a successful Lean build is not a claim of peer review or acceptance by an external venue.

## AI agents

Follow [AGENTS.md](AGENTS.md) for a step-by-step workflow and an example prompt. The same quality and attribution standards apply to human and AI-assisted contributions.
