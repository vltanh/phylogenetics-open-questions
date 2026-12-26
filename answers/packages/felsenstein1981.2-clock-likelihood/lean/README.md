# Clock likelihood source package

The Age and Edge tree models, F81 recursion and likelihood-ratio statistic are in ClockLikelihood/Defs.lean. ClockLikelihood/Results.lean proves the age-to-edge representation, the objective-value identity and the two arithmetic statements.

Palomar Challenge/Solution sources, comparator configuration and v0.4 metadata are in palomar/ClockLikelihood. The research note documents the scope and attribution. Build the pinned project with `lake build` and print the target axioms with `lake env lean scripts/Audit.lean`.
