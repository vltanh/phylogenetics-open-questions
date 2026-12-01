# Clock likelihood source package

The Age and Edge tree models, F81 recursion and likelihood-ratio statistic are in ClockLikelihood/Defs.lean. Four implementation statements and their drafts appear in ClockLikelihood/Results.lean. The general representation proof is unfinished. The same-likelihood-values proof depends on it.

Palomar Challenge/Solution sources, comparator configuration and v0.4 metadata are in palomar/ClockLikelihood. The research note documents the scope and attribution. Lean compilation, Comparator and axiom audits were deferred. To perform a future build with the pinned toolchain, run `lake build`; the optional audit is `lake env lean scripts/Audit.lean`.
