# Palomar draft package

The package has 12 target statements. `Challenge.lean` imports only Mathlib and independently defines the mathematical objects. Its 12 `sorry` terms are intentional challenge holes. `Solution.lean` repeats the same definitions and signatures and uses the complete proof-library drafts.

`comparator.json` names the challenge/solution modules and exact targets. NanoDa is enabled; the only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. `formalization.yaml` uses schema v0.4 and explicitly records draft status, source scope and pending verification. `targets.json` maps the targets to paper statements.

The directory is ready for the submission workflow **subject to successful compilation, strict axiom auditing and comparator validation**. None of those execution gates was run in this session. Do not describe the submitted candidate as kernel verified before those gates pass.

Run `python scripts/check_alignment.py` from the Lean project directory for the text-only consistency check. The source-reviewed statement correspondence is also in `docs/paper.tex` and the package metadata.
