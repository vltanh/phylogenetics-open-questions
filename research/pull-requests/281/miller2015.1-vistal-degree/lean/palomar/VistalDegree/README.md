# Independent Palomar review package

Result classification: **Claimed**. The draft claims a complete affirmative answer to `miller2015.1`; the precise mathematical/formal boundary is in `docs/STATEMENT_MAP.md`.

`Challenge.lean` imports only Mathlib and reproduces the canonical definitions. All 71 lemma/theorem bodies are deliberate challenge holes. Definitions of the concrete radical tower depend on earlier challenge obligations, rather than importing the solution or assuming its conclusions. `Solution.lean` independently replays the seven canonical proof modules under the same namespace. It has no proof holes or new axioms. The two files are separate compilation targets, not simultaneous imports.

`formalization.yaml` follows schema v0.4. `comparator.json` lists every target and the standard allowed Lean axioms. `checks/generate_submission.py --check` compares exact source replay, every exported signature, independent imports, and namespace/anonymous-section nesting. `checks/check_metadata.py` validates the schema and exact target list.

Lean, Lake, Comparator, NanoDa and a compiled axiom audit have **not** been run. All proof-status metadata says `proof-draft-uncompiled`; a configured future verification step is not a reported result. No external Palomar submission or author endorsement is claimed.
