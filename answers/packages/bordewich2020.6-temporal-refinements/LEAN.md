# Lean formalization of temporal network construction

[Proof map](docs/FORMALIZATION.md) · [Statement table](docs/theorem-map.tsv) · [Scope](docs/REPORT.md) · [Verification](docs/VERIFICATION.md)

The [library](lean/TemporalRefinement.lean) proves `TemporalRefinement.rank_construction` and `TemporalRefinement.total_power`. They give a bounded search, existence and optimality of a reverse assembly and an explicit charge bound for both reticulation conventions. They have no oracle or controller hypothesis. The [one-tape interface](lean/TemporalRefinement/Tape.lean) separates the implementation hypothesis `Compiles` from those results.

[Challenge](lean/palomar/TemporalRefinement/Challenge.lean) imports definitions only. [Solution](lean/palomar/TemporalRefinement/Solution.lean) discharges the independent statements. The [audit](lean/scripts/Audit.lean) checks every declaration of the library and Solution against the [permitted axioms](lean/palomar/TemporalRefinement/comparator.json).
