# Reproducing the checks

Run from the package root using Python 3.10 or later. The probability checks use the standard library. Metadata checks use PyYAML and jsonschema.

## Examples

```sh
python3 -B checks/verify.py
python3 -B checks/catalogue.py
```

* [verify.py](../checks/verify.py) tests exact rational lag expansions with signed, repeated and coincident bases. A Hankel calculation checks the least-base rule on a hierarchy.
* [chains.py](../checks/chains.py) enumerates hidden configurations and powers the one-step transition. From the aggregated joint distributions it deletes colors to find the root split, extracts signed rates and recurses.
* [network.py](../checks/network.py) traverses weighted graphs, checks transitive closure for incompatible routes, folds copies of vertices and conditions on downstream segments. The fixtures include equal heights, alternative lengths, hidden switches, a shortcut and the tied triangle.
* [sites.py](../checks/sites.py) checks likelihood spans with repeated and dependent vectors, a singular transition obstruction, the Figure S10 graphs before suppression, the tripod inverse, the four-sign contrast on unequal tripods, a zero holding probability and the reference correlations.

## Proofs

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
python3 -B -c 'import json, yaml, jsonschema; jsonschema.validate(yaml.safe_load(open("palomar/OrderedDisplays/formalization.yaml")), json.load(open("../checks/palomar-v0.4.schema.json")))'
cd ..
python3 -B checks/comparator.py
```

[Challenge](../lean/palomar/OrderedDisplays/Challenge.lean) imports the definitions and contains deliberate proof holes. [Solution](../lean/palomar/OrderedDisplays/Solution.lean) applies the proved library declarations. [Audit.lean](../lean/scripts/Audit.lean) imports every library and Solution module with private declarations visible. It calls `collectAxioms` on each declaration, permits only `propext`, `Classical.choice` and `Quot.sound`, checks target coverage and emits `.lake/route_deps.tsv`.

[comparator.py](../checks/comparator.py) uses the local toolchain's `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron` executables. It exports Challenge and Solution separately, then replays the solution through Lean, nanoda and verified con-ron.

## Manuscript and archive

Render [paper.tex](paper.tex) from `docs` with Tectonic. Set `ROUTE_CHECK` to the formalize-math-paper `route_check.py` script for the dependency comparison. Run the Lean audit first.

```sh
cd lean
python3 -B "$ROUTE_CHECK" extract ../docs/paper.tex | sed 's/[[:space:]]*$//' | diff -u ../docs/paper_routes.tsv -
python3 -B "$ROUTE_CHECK" check ../docs/paper_routes.tsv --deps .lake/route_deps.tsv --all
cd ..
python3 -B checks/package.py
(cd submission && sha256sum -c palomar-source.sha256)
```

The [route table](paper_routes.tsv) records references between manuscript labels. The comparison groups implementation lemmas under the results in the [statement table](theorem-map.tsv). [package.py](../checks/package.py) compares a fresh deterministic ZIP and checksum to the supplied archive.
