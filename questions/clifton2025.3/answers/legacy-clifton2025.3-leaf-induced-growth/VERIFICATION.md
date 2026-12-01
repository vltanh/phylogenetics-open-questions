# Verification and provenance

No new Lean, Comparator, paper or human-review check was performed by this migration.

The historical index records the following scope:

The public Lean theorem LeafGrowth.growth\_order proves S(n) = Θ(65^(n/10)) for the actual extremal function. The solution also proves the nth-root limit and sparse-deletion bounds. Independent integer checks cover 4,372 base trees. Integration replay adds a library entry point importing all 28 unchanged modules; the explicit Growth target, both original Comparator targets, NanoDa, Lean and a 1326-declaration whole-library axiom audit pass on the original v4.35 pins.

[Original package at immutable commit](https://github.com/vltanh/phylogenetics-open-questions/tree/91309e9b35fd394be8c7cc32707f13e91699ea13/drafts/clifton2025.3-leaf-induced-growth) · [Structured record](answer.json)

The original build inventory and PR associations are preserved verbatim in answer.json. Historical recorded outcomes are not new verification.

- Lake project: drafts/clifton2025.3-leaf-induced-growth; Lean toolchain: leanprover/lean4:v4.35.0; Initial build: Setup incomplete; Follow-up: Passed and axiom-audited (2 targets)
