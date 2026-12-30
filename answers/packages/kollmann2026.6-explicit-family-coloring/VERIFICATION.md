# Verification

Run the commands from the package root with the [Lean toolchain](lean/lean-toolchain), [dependency manifest](lean/lake-manifest.json) and Python 3.10 or later. Keep Python assertions enabled.

## Lean and manuscript

```sh
python3 -B checks/catalogue.py
(cd lean && lake build && lake env lean -DwarningAsError=true scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
python3 -B checks/lean_examples.py
```

The [catalogue check](checks/catalogue.py) verifies immutable dependency pins and target exports. [Synchronization](checks/sync_palomar.py) in check mode compares generated statements, wrappers, Comparator configuration and the audit against the library exports. With PyYAML and jsonschema installed, `python3 -B checks/catalogue.py --schema` validates the [metadata](lean/palomar/ExplicitCover/formalization.yaml) against the [schema](checks/palomar-v0.4.schema.json) and checks target alignment.

The only expected build warnings are statement placeholders in the [Challenge](lean/palomar/ExplicitCover/Challenge.lean). It imports the shared definitions. The [Solution](lean/palomar/ExplicitCover/Solution.lean) imports the proofs. The [audit](lean/scripts/Audit.lean) imports all library modules with bodies visible, traverses the environment and runs `collectAxioms` on their declarations, including auxiliary and private declarations and the Solution exports. Only `propext`, `Quot.sound` and `Classical.choice` are permitted.

The [reference check](checks/check_routes.py) compares numbered proof references in [paper.tex](docs/paper.tex) with `lean/.lake/route_deps.tsv` from the Lean audit. It checks the [reference snapshot](docs/paper_routes.tsv), the numbering order and coverage by the [proof map](docs/FORMALIZATION.md). Build the [PDF](docs/paper.pdf) with `tectonic docs/paper.tex`.

[Comparator replay](checks/comparator.py) uses fresh `leanexport` outputs, primitive targets from the pinned toolchain and local `lake comparator`. Lean, verified Con-Ron and NanoDa accepted the Solution. [Lean execution tests](checks/lean_examples.py) run the Boolean search on singleton and cherry references. They test the verifier on a normal diamond, a star and a network with a reticulation of indegree three, including rejected budgets, ineffective picks and a forbidden TCS coordinate reuse.

## Independent executable checks

```sh
python3 -B checks/verify.py
```

The [test driver](checks/verify.py) exercises [profile coloring](src/color_cover.py), [pair algorithms](src/pairs.py) and [network replay](src/network.py).

* Direct recursive restriction and picking test every labelled binary tree through five leaves up to child order, every effective reduction and every nonempty restriction in both modes. A separate mask recurrence minimizes covers directly from replay. It tests the matching algorithm on every ordinary pair family through five leaves and the winner table on every mixed pair assignment through four leaves, with seeded samples at five. Singleton survival and duplicate requests are included.
* For every simple graph through five vertices, a direct graph coloring search tests the comb, perfect and anchored triple constructions and replays the reconstructed covers. The subdivision formula is compared with direct vertex cover search through four vertices. A long comb exercises the iterative traversal.
* Named graph simulation agrees with recursive binary tree reduction through four leaves. The checks cover the diamond substitution in both target formats, a target infeasible for the TCS flag, and a reduction using a higher-degree root and reticulation.

With SciPy installed, run `python3 -B checks/approximation.py`. The [approximation check](checks/approximation.py) compares the boundary table, the full winner table and [rounded rows](src/round_pairs.py) against direct cherry replay. It covers all mixed pair and singleton assignments up to three leaves and seeded samples through six.

The manuscript uses exact rational linear programming. The executable uses HiGHS to propose the endpoint choices and dual multipliers, clips inequality multipliers to their required sign and evaluates the lower bound over exact rational numbers. Every variable for an optimum integral cover is bounded by the number of requests. Subtracting this number times the sum of the positive dual constraint violations therefore preserves a valid lower bound. The ceiling is valid by integrality. The matching and row construction use integer arithmetic. If a proposed loss assignment does not admit a matching at twice this lower bound, the program reports an arithmetic error.

The finite searches test the implementations. The general statements use the Lean proofs.

## Standalone sources

```sh
python3 -B checks/package_submission.py --check
(cd submission && sha256sum -c SHA256SUMS)
```

The [archive tool](checks/package_submission.py) checks the member names, member contents and checksum. Without `--check` it assembles the source archive from the manuscript, documentation, code, proofs and license.
