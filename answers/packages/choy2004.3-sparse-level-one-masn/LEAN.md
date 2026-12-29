# Lean formalization of maximum topological agreement

[Proof map](docs/FORMALIZATION.md) · [Statement table](docs/theorem-map.tsv) · [Scope](docs/REPORT.md) · [Reproduction](docs/VERIFICATION.md)

The [library](lean/SparseMasn.lean) proves `SparseMasn.subquadratic_agreement` for binary rooted networks satisfying the gall intersection hypothesis. `SparseMasn.strict_convention` proves the implication from the cycle condition in [Defs](lean/SparseMasn/Defs.lean). The theorem quantifies over the actual graph, state grammar and compressed score and side tables. It supplies separators with a bounded integer work charge, a solution of the update equations, and an optimal switched tree for every solution.

[Challenge](lean/palomar/SparseMasn/Challenge.lean) imports definitions only. [Solution](lean/palomar/SparseMasn/Solution.lean) imports the proof library. The declaration audit checks the full library and the Solution against the [permitted axioms](lean/palomar/SparseMasn/comparator.json). The independent challenge statements are the only intentional proof placeholders.
