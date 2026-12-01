# Catalogue v2

## Records and storage

`questions/`, `answers/`, `relationships/`, `formalizations/`, `contributors/`, `permissions/`, `reviews/`, `verifications/` hold independent JSON records. Collections may contain individual JSON records or arrays of records. IDs are stable; directory layout is not identity. An answer can relate to many questions, and both answers and questions may have zero or more Lean formalizations. Research artifacts live under `answers/packages/` (or an immutable external reference); Lean and Palomar artifacts may live with the package, with separately indexed formalization records. New standalone formalizations may live under `formalizations/<id>/lean/` and `palomar/`. Legacy records may carry a provenance object, never a new attestation.

## Status and attribution

Question: open, partial, claimed, solved. Answer: claimed, established, disputed, withdrawn, superseded. Origin: original, literature, literature_derived; unclassified is an import-only holding state. Relationships: resolution, partial_answer, extension, alternative_proof, correction; unclassified is import-only. A counterexample resolving a conjecture is a resolution. A complete theorem for a restricted model is a partial answer to a broader problem. A solved question can receive original extensions. For combined resolutions use an explicit synthesis answer with dependencies. Bibliographic records can establish resolution independently of Lean. A literature citation alone does not prove that a manuscript is original or that it resolves the question. Each question records the basis for its status. For derived status, only relationships with a current independent positive fidelity assessment count; complete established answer => solved, complete claimed answer => claimed, partial answer => partial, otherwise open. Extensions never change status alone. Establishment remains a documented maintainer decision pending a project-wide acceptance policy; machine or AI checks alone do not confer it.

Use one contributor registry for human, AI and machine identities; permissions grant specific assessment types. External authors may be credited from the citation without asserting that they participate in this repository; unresolved author attribution is explicit. Human and AI assessments must not be combined. A contributor is not automatically an authorized verifier. Contributor roles are determined by the target records. Self-assessment does not count as independent. Maintain a history of permissions and assessments; do not silently edit prior results. Restrict permissions, CI and validation rules through protected maintainer review (GitHub rulesets/branch protection must be configured by the maintainer).

## Assessments

Mathematical review targets the paper/result. Answer fidelity targets a relationship (question versus answer and claimed scope). Question statement fidelity compares the original question to Lean. Answer statement fidelity compares the paper theorem to Lean, while proof fidelity compares the paper argument to Lean. A different valid formal proof can pass statement/kernel checks but fail proof fidelity. Elaborating a question requires no proof. Kernel verification requires actual proof checking and an axiom audit; never count deliberate Challenge placeholders as proved results. No formalization coverage field. Semantic outcomes: passed, minor_discrepancy, substantive_discrepancy. Machine outcomes: passed, failed. Absence of a record is unverified/unchecked. Every completed assessment requires a nonempty explanatory note, evidence, identity, date and revision. Disagreements remain visible; substantive discrepancies block automatic positive aggregation. Reviews and verifications are not interchangeable.

## Revision and trust

The target digest covers the target record and linked question/answer metadata; assessment evidence must also pin the exact source commit including proof artifacts. A digest alone is not a proof of authorship or verifier authentication. The validator checks permissions, record shapes, relationships and stale digests; maintainer review must authenticate the submitting identity, ensure independence and examine evidence. Do not grant permissions through an untrusted contribution. A changed target digest makes prior assessments historical; when only proof files change, use a new immutable source reference or revise the target metadata and reverify. No automatic import of old Verified labels or notes as new human/AI/machine assessments. Actual Lean runs must pin the relevant toolchain and audit the target declarations. A green metadata CI is not a green Lean proof check.

Question-status display fields are excluded from semantic fingerprints to avoid invalidating the very assessments that justify a status change. Authorization is checked when aggregating current results.

## Browsing and contributing

Run `python tools/catalogue/index.py --output catalogue-index.json` to export all records with question and answer cross-links. Run it without an output path for record counts. A question from the literature has bibliographic source fields. An original question sets `source.type` to `original` and records its registered human author IDs, date and context.

Use the [package map](package-map.tsv) to locate an artifact by its path, question, answer or PR. See the [PR label audit](pr-label-audit.tsv) for source revisions and scope decisions.

The original PR snapshots, source tables and research notes are available in the [pinned source archive](https://github.com/vltanh/phylogenetics-open-questions/tree/f1b72f26a0a0763302ac7caf90e0f060fc6fd719).
