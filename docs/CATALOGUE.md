# Catalogue

## Records and storage

`questions/`, `answers/`, `relationships/`, `formalizations/`, `contributors/`, `permissions/`, `reviews/`, and `verifications/` hold JSON records. Each file contains one record or an array of records. Use stable IDs to refer to records. An answer can relate to many questions, and both answers and questions may have Lean formalizations. Research artifacts live under `answers/packages/` or at immutable external references. Lean and Palomar artifacts may live with the research package or in a standalone package under `formalizations/<id>/`, with source in `lean/` and Palomar files in `palomar/`. Formalization records index these artifacts.

## Status and attribution

Question status is `open`, `partial`, `claimed`, or `solved`. Answer status is `claimed`, `established`, `disputed`, `withdrawn`, or `superseded`. Specify an answer origin of `original`, `literature`, or `literature_derived`. When linking an answer to a question, use `resolution`, `partial_answer`, `extension`, `alternative_proof`, or `correction`. A counterexample that settles a conjecture is a resolution. A complete theorem for a restricted model is a partial answer to a broader problem. A solved question can receive original extensions. For combined resolutions, use a synthesis answer that lists its dependencies. A literature answer can establish a resolution by citing the result and explaining how its hypotheses and conclusion match the question.

Each question records the basis for its status. Derived status uses relationships with a current, independent, positive answer-fidelity assessment. A complete established answer gives `solved`, a complete claimed answer gives `claimed`, and a partial answer gives `partial` when no complete answer qualifies. Otherwise the derived status is `open`. Extensions leave question status as is. Establishing a result requires a documented maintainer decision.

Use one contributor registry for human, AI, and machine identities. Permissions grant specific assessment types, and target records establish contributor roles. Credit external authors using the citation and flag any unresolved attribution. Record human and AI assessments separately and reserve independent assessment for contributors who are independent of the target work. Preserve the audit trail for permissions and assessments. Maintainers protect permission and validation rules through GitHub rulesets or branch protection.

## Assessments

Mathematical review targets the paper or result. Answer fidelity checks whether an answer addresses the question to the extent claimed by the relationship. Question statement fidelity compares the source question to Lean. Answer statement fidelity compares the paper theorem to Lean, and proof fidelity compares the paper's argument to the formal proof. An alternative formal proof can pass statement and kernel checks and still differ from the paper's proof. Statement elaboration checks that Lean accepts a statement. Kernel verification checks the proof and audits its axioms. Challenge placeholders state targets whose proofs belong in the Solution.

Semantic outcomes are `passed`, `minor_discrepancy`, and `substantive_discrepancy`. Machine outcomes are `passed` and `failed`. A target without a corresponding assessment record is unchecked for that assessment type. Every completed assessment requires an explanatory note, evidence, identity, date, and revision. Record disagreements explicitly. Substantive discrepancies block automatic positive aggregation.

## Revision and trust

The target digest covers the target record and relevant linked metadata. Assessment evidence pins the exact source commit containing the proof artifacts. The validator checks permissions, record shapes, relationships, and target digests. Maintainers authenticate contributors, check independence, and examine assessment evidence. Permission grants require trusted maintainer review.

An assessment applies to a target with a matching digest. If proof files change, pin an immutable source reference or update the target metadata, then verify the proof again. Source labels and notes document provenance. Assessment credit requires an assessment record with its own evidence. Lean verification requires running the pinned toolchain and auditing the target declarations.

Question-status display fields are excluded from semantic fingerprints to avoid invalidating the very assessments that justify a status change. Authorization is checked when aggregating current results.

## Browsing and contributing

Run `python tools/catalogue/index.py --output catalogue-index.json` to export all records with question and answer cross-links. Run it without an output path for record counts. A question from the literature has bibliographic source fields. An original question sets `source.type` to `original` and records its registered human author IDs, date and context.

Use the [package map](package-map.tsv) to locate an artifact by its path, question, answer or PR. See the [PR label audit](pr-label-audit.tsv) for source revisions and scope decisions.

For PR snapshots, source tables, and research notes, see the [pinned source archive](https://github.com/vltanh/phylogenetics-open-questions/tree/f1b72f26a0a0763302ac7caf90e0f060fc6fd719).
