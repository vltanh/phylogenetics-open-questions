# Palomar package

The package has 12 target statements. `Challenge.lean` imports only Mathlib and independently defines the mathematical objects. Its 12 `sorry` terms are intentional challenge holes. `Solution.lean` repeats the same definitions and signatures and uses the proof library.

`comparator.json` names the Challenge and Solution modules and the exact targets. NanoDa is enabled. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. `formalization.yaml` records verification and proof scope in schema v0.4. `targets.json` maps the targets to paper statements.

The pinned Lake build and axiom audit passed. Lean and NanoDa accepted all
12 targets in Comparator replay. Palomar submission is pending.

Run `python scripts/check_alignment.py` from the Lean project directory for the text-only consistency check. The source-reviewed statement correspondence is also in `docs/paper.tex` and the package metadata.
