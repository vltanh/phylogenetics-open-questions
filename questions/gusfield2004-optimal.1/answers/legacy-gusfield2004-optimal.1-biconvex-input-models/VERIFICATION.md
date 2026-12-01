# Verification and provenance

No new Lean, Comparator, paper or human-review check was performed by this migration.

The historical index records the following scope:

Verified Partial PR #318: all42 original theorem statements and Defs.lean preserved. Concrete connected graph families, deterministic pq and finite-randomized (1-2epsilon)pq expected baseline query bounds, and the2/3 cover gap are kernel checked. Exact edge count, degrees, lists and convex order are absent from the entry oracle; these hypotheses are explicit. Published input-size O(v+e) algorithms do not establish a vertex-linear bound in the source intended representation or end-to-end sequence complexity. All original targets, both kernels, complete audit, exact checks and refreshed artifacts pass. The original PR remains open; no complete Literature/Solved claim.

[Original package at immutable commit](https://github.com/vltanh/phylogenetics-open-questions/tree/91309e9b35fd394be8c7cc32707f13e91699ea13/drafts/gusfield2004-optimal.1-biconvex-input-models) · [Structured record](answer.json)

The original build inventory and PR associations are preserved verbatim in answer.json. Historical recorded outcomes are not new verification.

- Lake project: drafts/gusfield2004-optimal.1-biconvex-input-models/lean; Lean toolchain: leanprover/lean4:v4.37.0-rc1; Initial build: Compilation failed; Follow-up: Passed and axiom-audited (10 targets)
