# Verification guide

Run from the package root using Python 3.10 or later. The graph checks use the standard library. Metadata checks use PyYAML and jsonschema.

## Examples

Run with assertions enabled. The program prints the [cycle and marker example](../checks/example.json) after the graph checks pass.

```sh
python3 -B checks/verify.py | diff -u checks/example.json -
python3 -B checks/catalogue.py
```

* [graphs.py](../checks/graphs.py) compares branch and bound to enumeration of internal injections on seeded mixed multigraphs. It checks the metric identities, contraction on forgetting directions, full-radius isomorphism test, independent name changes and invalid inputs.
* The rooted examples in [graphs.py](../checks/graphs.py) include parallel arcs, a crown that projects to a loop, marker recovery and distinct rootings of one projected tree. The level-two example tests both direction conventions at increasing radii. The repeated-link example checks the individual rational shares and their sum.
* [verify.py](../checks/verify.py) checks strict cycle keys under rotation, reversal and changes of hybrid position or cycle order. It compares explicit cut-edge transfers to terminal interchanges, computes unordered rooted-subtree discrepancies and tests marker restoration on parallel copies.
* [catalogue.py](../checks/catalogue.py) checks the configuration, target table and formalization metadata.

## Proofs

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
cd ..
python3 -B checks/comparator.py
```

[Challenge](../lean/palomar/RootedEdgeSupport/Challenge.lean) imports the definitions and contains deliberate proof holes. [Solution](../lean/palomar/RootedEdgeSupport/Solution.lean) applies the proved library declarations. [Audit.lean](../lean/scripts/Audit.lean) imports every library and Solution module with private declarations visible. It calls `collectAxioms` on each declaration, permits only `propext`, `Classical.choice` and `Quot.sound`, checks target coverage and emits `.lake/route_deps.tsv`.

[comparator.py](../checks/comparator.py) uses the local toolchain's `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron` executables. It exports Challenge and Solution separately, then replays the solution through Lean, nanoda and verified con-ron.

## Manuscript and archive

Render [paper.tex](paper.tex) from `docs` with Tectonic. Set `ROUTE_CHECK` to the formalize-math-paper `route_check.py` script for the dependency comparison. Run the Lean audit first.

```sh
cd lean
python3 -B "$ROUTE_CHECK" extract ../docs/paper.tex | sed 's/[[:space:]]*$//' | diff -u ../docs/paper_routes.tsv -
python3 -B "$ROUTE_CHECK" check ../docs/paper_routes.tsv --deps .lake/route_deps.tsv --all
cd ..
python3 -B checks/package.py
sha256sum -c palomar-source.zip.sha256
```

The [route table](paper_routes.tsv) records references between manuscript labels. The comparison groups implementation lemmas under the results in the [statement table](theorem-map.tsv). [package.py](../checks/package.py) compares a fresh deterministic ZIP and checksum to the supplied archive.
