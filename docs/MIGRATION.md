# Main-branch classification and migration

Pinned main snapshot: [130fb752aed7043ac2d37f5c6ffa41c2b98cfb3e](https://github.com/vltanh/phylogenetics-open-questions/commit/130fb752aed7043ac2d37f5c6ffa41c2b98cfb3e).

The classified catalogue contains **6598 questions, 1678 answer records, 1801 question–answer relationships and 765 answer formalization references**. All 756 indexed research packages and three previously unindexed curated packages are included. See [migration report](../tools/catalogue/migration-report.json) and [classification report](../tools/catalogue/classification-report.json).

The classification records use each package's declared scope (Settles/Advances), current question evidence, and direct PR provenance. Original means a claimed project result, not independently established novelty. Literature resolutions and separately claimed extensions are distinct records. Duplicated proposals remain attributable; two explicitly superseded variants name their canonical PRs. Cases where the scope remains ambiguous are retained as unclassified relationships. Pending literature candidates do not silently promote question status.

All historical question statuses and original source text are retained. Historical Lean build and axiom-audit results are normalized separately from new assessment records. No human or AI mathematical review, answer fidelity, statement fidelity, proof fidelity, or new kernel verification is inferred. No standalone Lean question statements were found in the complete main questions tree; embedded question declarations require source inspection.

The exact package subtree is mirrored at [answers/packages](../answers/packages/). Original paths remain temporarily for compatibility with open research PRs and existing workflows. All three previously unmapped Lean projects were reconciled. The snapshot audit compares literal TSV fields, including quote characters, against JSON; CSV quote processing is deliberately disabled.
