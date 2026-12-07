# Verification

Run from the package root with Python 3.10 or newer and the pinned Lean toolchain.

```sh
python3 orientation.py examples/triangle.json
python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
(cd submission && sha256sum -c SHA256SUMS)
```

The executable checks compare queue-forced orientations with exhaustive edge directions and check graph decoding, selector equivalence, and vertex relabelling. [Recorded results](../checks/results.json)

The Lean model describes an arc relation with a topological order. Its binary indegree condition requires indegree zero at the root and indegree one or two elsewhere. The component count takes the number of entering arcs as a hypothesis. The completeness theorem takes the component ranks and the absence of external reticulations as hypotheses. The cycle bound assumes coverage of nonbridges, and the placement bound assumes disjoint components. The selector equivalence takes a witness for each tuple of chosen options, and the rank result uses explicit vertex and edge formulas. [Lean proofs](../lean/BridgeOrientation/Main.lean)

The manuscript proves the bridge structure, cycle-basis coverage, queue algorithm and its runtime, selector graph realization and recognition, and the complexity reductions. The membership predicate in the hardness proof compares options across distinct components of a constructed class. [Manuscript](paper.pdf)

The Comparator configuration checks statement agreement and proof dependencies for the displayed formal scope. [Configuration](../lean/palomar/BridgeOrientation/comparator.json)
