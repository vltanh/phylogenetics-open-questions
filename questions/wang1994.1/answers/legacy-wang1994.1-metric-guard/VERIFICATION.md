# Verification and provenance

No new Lean, Comparator, paper or human-review check was performed by this migration.

The historical index records the following scope:

Upgraded verified PR #533 from Partial to Claimed after literal source review: p347 asks changing the score scheme in the existing proof, whose Table4 depends on constant degree bound k rather than graph size n. All original Lean files,29 theorem declarations,16 targets and configuration byte-identical. Exact guard counts, alignment bounds, fresh-center dichotomy and obstruction are kernel checked. Standard L-reduction/complexity consequences and fixed computable score encoding are explicit paper arguments, with P!=NP only in the degenerate-table decoder consequence. Broader metric MAX SNP-hardness using a different construction remains open; it is outside this literal question. No complete published table-only resolution found; unpublished answer remains Claimed.

[Original package at immutable commit](https://github.com/vltanh/phylogenetics-open-questions/tree/91309e9b35fd394be8c7cc32707f13e91699ea13/drafts/wang1994.1-metric-guard) · [Structured record](answer.json)

The original build inventory and PR associations are preserved verbatim in answer.json. Historical recorded outcomes are not new verification.

- Lake project: drafts/wang1994.1-metric-guard/lean; Lean toolchain: leanprover/lean4:v4.36.0; Initial build: Not yet run; Follow-up: Passed and axiom-audited (16 targets)
