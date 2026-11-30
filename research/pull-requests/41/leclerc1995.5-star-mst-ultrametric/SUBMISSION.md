# Palomar submission package

Use `lean/` as the project root and include `docs/paper.pdf` and `docs/paper.tex` as the manuscript. The project pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

`lean/palomar/StarMST/` contains the independent Challenge, matching Solution, comparator policy and official-schema v0.4 metadata. Seventeen targets align with the paper. Shared definitions and all proof-module/Challenge/Solution signatures are checked by `lean/scripts/check_sources.py`.

**Prepared, not submitted; source-reviewed and uncompiled.** Lean elaboration, kernel checking, the future `scripts/Audit.lean` audit, Comparator and NanoDa remain to be run. The configured standard-axiom allowance is a policy rather than an observed dependency report. Only designated Challenge target bodies contain placeholders.

The formal reduction uses numerical four-point and ultrametric conditions. The usual graph realization and the cited classical hardness of continuous squared-loss ultrametric fitting are explicitly outside the Lean scope.
