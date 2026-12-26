# Verification record

The pinned Lean build and the project declaration audit passed. The local Comparator replay accepted the Solution in the default Lean kernel, NanoDa and verified Con-Ron. The [formalization guide](docs/FORMALIZATION.md) records exactly which parts of the manuscript use these proofs.

## Source and declaration checks

Run from the package root with Python 3, PyYAML and the toolchain selected by [lean-toolchain](lean/lean-toolchain).

```sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
```

The synchronization script compares the signatures from the implementation modules with the [Challenge](lean/palomar/TwoCycleChains/Challenge.lean) and [Solution](lean/palomar/TwoCycleChains/Solution.lean), verifies the Comparator target order and checks the audit module list. Both interfaces share the finite model definitions. The Challenge contains intentional admissions. The proof library and Solution are checked separately by `Lean.collectAxioms` on every local declaration, including private helpers. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. The audit emits the proof dependencies for comparison with [the manuscript routes](docs/paper_routes.tsv).

With Comparator and its checkers installed, run from the Lean project root.

```sh
python3 -B ../checks/comparator.py
```

The verified Con-Ron replay uses the same theorem list with `con-ron --verified --jobs=2` enabled.

## Exact arithmetic checks

Run from the package root with Python 3 and its standard library. Leave assertions enabled.

```sh
python3 -B checks/verify.py
python3 -B checks/independent_audit.py
python3 -B checks/context.py
python3 -B checks/compress.py checks/example.json
```

[The forest oracle](checks/forest_oracle.py) enumerates independent parental choices and labeled mergers. [The independent calculation](checks/independent_audit.py) obtains edge probabilities from the pure-death rates and suppresses the root directly in the adjacency graph. The conditional outside-middle gap is `4705859/201326592`, and the unconditional gap in the positive graft is `4705859/206158430208`. The full quintet law test compares the individual topology differences in the outside-middle and outside-cherry orbits.

[The response checks](checks/response.py) evaluate quintet marginals on the labeled caterpillar, invert the probe formulas, and test the distinct singleton-entry and lower-merger cases. They check the scalar sign bracket and spacer inequality and use exact interpolation for the Jacobian determinant. These examples test the observation interpretation and arithmetic. Existence at the real root and the dense open regularity statement use the Lean proofs.
