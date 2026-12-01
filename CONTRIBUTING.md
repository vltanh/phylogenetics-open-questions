# Contributing to Formal Phylogenetics

The project welcomes human and AI-assisted contributions: original questions, literature questions, formalizations, complete or partial answers, external answer records, audits and corrections. Keep authorship, responsibility, source fidelity and evidence transparent. Apache-2.0 applies to contributions here; do not import externally licensed work without permission.

## Repository structure

```text
contributors.json
schemas/{question,answer,contributors}.schema.json
questions/
  <question-id>/
    question.json
    README.md                 optional human-readable explanation
    Statement.lean            optional canonical formal question
    answers/
      <answer-id>/
        answer.json
        README.md             required for new local research packages
        VERIFICATION.md       actual checks and limitations
        paper/
          paper.tex
          references.bib
          paper.pdf           when renderable
          figures/            optional sources
        lean/
          lean-toolchain
          lakefile.toml       or lakefile.lean
          lake-manifest.json
          <Module>/
            Definitions.lean
            Main.lean
            ...               proof modules
          scripts/Audit.lean
          palomar/<Module>/
            Challenge.lean
            Solution.lean
            comparator.json
            formalization.yaml
        checks/               independent code, certificates, fixtures
tools/
  registry.py
  requirements.txt
  tests/
  templates/
.github/
```

Metadata is canonical. Do not hand-maintain a global table or move a question when its status changes. Generated indexes are JSON views. Historical payloads are preserved under a legacy answer's `payload/` directory, with original immutable links and a separate metadata record. New contributions use the canonical package layout above. See [MIGRATION.md](MIGRATION.md).

## Contribute a question

1. Search all questions, prior papers, issues and open/closed PRs for duplicates or equivalent formulations. Identify the genuine open component and related work.
2. For a literature question, preserve its original source title, author text, year, DOI/URL, precise location, assumptions and statement. Credit the cataloguer and formalizer separately. For an original conjecture, name consenting human originators and responsible contributors, date, motivation, exact statement, and relationship to known results. Do not claim originality merely because a search found no duplicate.
3. Choose a stable ID (literature IDs retain the existing convention; original questions use e.g. `handle2026-short-topic.1`). Fill `question.json` against its schema. Use the actual kind and topic tags. New unresolved questions start open.
4. When feasible write `Statement.lean` with a transparent definition and exact theorem/conjecture target; document source correspondence and any simplification. A statement-only theorem may use an explicitly identified `sorry`; it is never an answer. Register its location, contributor roles, scope and fidelity evidence in `formalizations`. External formal statements can also be registered using immutable references. A new question is welcome without a Lean statement; leave formalizations empty, do not invent one.
5. Add an optional README explaining context, known results and importance; preserve distinct author credit. Open one focused PR for the new question or formalization, with the ID, novelty/source and status.

## Contribute an answer

1. Read the question's exact source, its canonical formal statement if available, existing internal/external answers, prior literature and open/closed PRs. Do not duplicate or claim known work as new.
2. Choose an independent stable answer ID, e.g. `handle-short-result`. Multiple independent answers can coexist under a question; revisions keep their ID. Answer coverage is complete, partial, or not-an-answer; unclassified is reserved for imports with insufficient evidence. Use `settles` and `advances` for all question IDs actually settled or advanced. Do not call a theorem answering only a restricted variant a complete answer.
3. Fill answer.json. Name responsible human claimants who authorized the submission; human authors must match the actual work. The person who indexes an external result is a curator, not its author or claimant. Use `locations` for local packages, pinned repository commits and paths (and theorem declarations), papers/DOIs, preprints, Palomar entries or other durable references. Multiple locations can point to one result. External records require no copied proof/paper. Credit the original authors as external named people or registered contributor IDs; do not require them to join the project.
4. For local mathematical contributions include the manuscript, formalization and evidence specified below. Missing pieces must be explicit; never imply an unrun check passed. External records explain why the cited theorem addresses the question, with a locator and coverage; preserve the original license and do not imply human or Lean review.
5. Update question status only if supported by evidence: open, partial, claimed (a proposed complete answer), solved (checked published resolution). A formalization, audit or new partial result does not invalidate stronger evidence. Record the reason. Review, coverage, status, lifecycle and verification are independent.

## Local answer README

Required headings: Title and summary; Original question (source, exact scope); Claim (numbered result, quantifiers and restrictions); Significance and proof idea; Paper and formalization (links and theorem-to-declaration table); Verification and limitations; Citation and credits. Display named authors/claimants, AI assistance, actual human review and source references. Include reproduction commands or link VERIFICATION.md. Do not call a claim a draft.

## Manuscript

Use `paper/paper.tex`, standard article/amsart class, AMS math environments and `references.bib`. Include a human author byline (consent required), abstract, introduction (original question, motivation and prior literature), definitions and precise hypotheses, numbered main results with self-contained proofs, algorithm inputs/outputs/correctness/complexity where relevant, experiments and limitations, paper-to-Lean correspondence, conclusion, author contributions/AI disclosure and references. Render the PDF when possible. Include source figures, reproducible code, dependencies and actual results. A finite computation does not prove an infinite claim without a justified reduction. For a short literature or statement-only contribution a rigorous explanation and linked source may suffice.

## Lean and Palomar

Pin the Lean toolchain and dependencies; include the lockfile. Use a self-contained Lake project for local results. Definitions must match the original source; document any bridge from the source problem to the formal abstraction. Numbered paper statements must map to exact formal declarations. A proof must not depend on admitted targets, sorryAx, custom unproved axioms or an assumed conclusion.

A Palomar-ready package contains:

- **Challenge.lean:** exact named theorem/definition targets, faithful minimal definitions, permitted imports, clear documentation; intentional statement placeholders only here.
- **Solution.lean:** identical target names/types and real proofs, independent of admitted Challenge declarations.
- **comparator.json:** challenge_module, solution_module, theorem_names, definition_names, permitted_axioms (normally propext, Classical.choice, Quot.sound); configure the current Comparator according to registry requirements.
- **formalization.yaml:** current [upstream schema](https://github.com/mathlib-initiative/formalization.yaml), exact project title, scope, human authors/maintainers, Apache-2.0 where applicable, source relationships, classification, automation, fidelity, statement alignment and actual review.
- **Audit.lean:** audit exact theorem dependencies and report actual axioms. For the exact submitted revision, ensure license and path metadata match [Palomar](https://palomar-registry.org/how-to-submit)'s requirements.

Run and report the applicable commands (from the local answer directory):

```sh
(cd paper && latexmk -pdf paper.tex)
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
# If configured:
# lake env lake comparator --config=palomar/<Module>/comparator.json
```

Record commands, versions, revision and evidence in VERIFICATION.md. Mark not-run, failed, timeout, not-applicable or unknown explicitly; never equate a successful build with a successful audit or source-fidelity review. An external Palomar entry records its actual URL and pinned commit, not a new registration. Prepare packages without externally submitting unless authorized.

## Credit and submit

Use [CONTRIBUTORS.md](CONTRIBUTORS.md). Add consenting human contributors to contributors.json once. Record roles and actual automation in question/answer records. For external authors, cite them without claiming they participate in this project. Submit one focused PR with question and answer IDs, type of contribution, exact scope, source, related work, rights, evidence and gaps. Do not merge your own PR. Run the validator and relevant builds; the schemas validate structure, not truth, consent or novelty.

```sh
python -m pip install -r tools/requirements.txt
python tools/registry.py validate
python tools/registry.py index --output /tmp/phylogenetics-index.json
# Optional: generate or refresh human-readable question pages.
python tools/registry.py render
```
