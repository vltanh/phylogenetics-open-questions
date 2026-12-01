# Catalogue migration

Source snapshot: [0072088a6ce2dc937f798b3c47a477e9f1b55348](https://github.com/vltanh/phylogenetics-open-questions/commit/0072088a6ce2dc937f798b3c47a477e9f1b55348).

Imported 6598 questions, 1662 answer records (including 748 indexed and three recovered legacy package records), 1785 question-answer associations and 757 Lean project references. See [machine-readable import report](../tools/catalogue/migration-report.json).

The old status, scope, works, draft paths, PR references and historical build details are preserved as provenance, not promoted to new reviews. Literature evidence and repository packages have separate answer IDs even when both concern a solved question. Unclassified origin/relationship records require individual source-based triage. No human or AI verifier records are inferred from legacy labels; no fresh Lean runs are asserted. The imported Lean references concern answer formalizations; question-only formalizations require individual identification.

The exact legacy package subtree is available at [answers/packages](../answers/packages/) as well as its old path. Both use identical Git object identities at import; this does not double stored Git blobs. The old paths, TSVs, generated question pages and research indexes remain compatibility sources to avoid breaking open PRs, existing links, and workflows. The metadata records refer to immutable original sources. Reconcile legacy references and open PRs before deleting compatibility paths; no existing research was discarded.

All three initially unmapped Lean project paths were reconciled against their actual README files and PR-to-package mappings.
