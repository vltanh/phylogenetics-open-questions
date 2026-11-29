# Palomar submission package

Use `lean/` as the project root and include `docs/paper.pdf` and `docs/paper.tex` as the manuscript. The project pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

`lean/palomar/BroomToric/` contains the independent Challenge, matching Solution, comparator policy and official-schema v0.4 metadata. Twenty-three targets cover the paper's complete fibers, degree bounds, original-variable transfer and symmetric obstruction grades. Source-only validation:

```bash
python3 lean/scripts/check_package.py
python3 lean/scripts/sync_challenge_defs.py --check
```

**Prepared, not submitted; source-reviewed and uncompiled.** Lean elaboration, kernel checking, the future `scripts/Audit.lean` audit, Comparator and NanoDa remain to be run. The configured standard-axiom allowance is a policy rather than an observed dependency report. Only designated Challenge target bodies contain placeholders.

The Lean theorem concerns explicit configuration fibers and move-chain obstructions. The standard toric-ideal/Markov-basis correspondence is cited background, not a new axiom or a claimed formalization of polynomial ideals.
