# Source correspondence and Lean scope

Gramm’s §§3.2 and 10.1.1 use prescribed positive retained dimensions. Trapp and Prokopyev prove exact input-dimension algorithms. Hochbaum and Levin, §2, use the fixed-order deletion constraint for each forbidden comparison. Their approximation objective is discarded area. The manuscript uses separate deletion budgets and proves an exact algorithm that preserves both retained dimensions. [Gramm](https://d-nb.info/973911271/34) · [Trapp and Prokopyev](https://doi.org/10.1287/ijoc.1090.0358) · [Hochbaum and Levin](https://doi.org/10.1145/2438645.2438651)

The Lean declarations cover the absence of a violating adjacent comparison exactly when a row is pairwise increasing, the corresponding scan over the supplied matrix rows, and the bound on search visits. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The archive holds the standalone project at its root. [Comparator configuration](../lean/palomar/OrderConflicts/comparator.json)

A companion manuscript gives a polynomial kernel through tie obstructions and opposite-order obstructions, of rank at most four, and proves the exact induced-edge optima of the two Clique constructions. Those results are manuscript proofs. [Companion manuscript, Theorems 2–3](https://github.com/vltanh/phylogenetics-open-questions/blob/380554f1574495a86103bfc67ffcd08c1c59165a/docs/paper.pdf)
