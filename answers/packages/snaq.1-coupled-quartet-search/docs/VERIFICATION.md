# Verification guide

Run from the package root using Python 3.10 or later. The probability checks use the standard library. Metadata checks use PyYAML and jsonschema.

## Examples

Run with assertions enabled. The Python check prints the level-two reference data on standard output when all checks pass.

```sh
python3 -B checks/verify.py | diff -u checks/example.json -
python3 -B checks/catalogue.py
```

* [forests.py](../checks/forests.py) enumerates full ancestral forests including events after the first merger. The weight of each ordered sequence comes from partial fractions of the Kingman waiting factors. Projection to quartets tests the shared recursion and [reference rows](../checks/reference.tsv). Tests include simultaneous five-slot projection and repeated species locations.
* [verify.py](../checks/verify.py) checks the analytic tree case, alternate topological orders, parent order reversal, distinct sampled lineages per species, displayed switches, reticulation stacks, shortcuts and boundary parameter values.
* [panel.py](../checks/panel.py) compares topology generation to direct digraph enumeration and arbitrary internal permutations for three tips and one hybrid. It searches the full four-tip panel through two hybrids on a fixed rational grid. It tests coupling, ambiguity, interval bounds and rejection of altered score certificates. The paired level-two example checks the manuscript formulas, a change of inheritance model and the exchange of B and C.

## Independent numerical evaluation

Use Julia 1.11.7 and the [locked environment](../checks/julia/Manifest.toml). The initial installation can require network access.

```sh
julia --startup-file=no --project=checks/julia -e 'using Pkg; Pkg.instantiate(); include("checks/pinned_qgof.jl")'
```

The [Julia test](../checks/pinned_qgof.jl) constructs the networks from extended Newick and compares every expected quartet with the rational forest reference at inheritance correlations zero and one. It uses absolute tolerance `1e-12` and relative tolerance `1e-10`.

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

[Challenge](../lean/palomar/CoupledQuartets/Challenge.lean) imports the definitions and contains deliberate proof holes. [Solution](../lean/palomar/CoupledQuartets/Solution.lean) applies the proved library declarations. [Audit.lean](../lean/scripts/Audit.lean) imports every library and Solution module with private declarations visible. It calls `collectAxioms` on each declaration, permits only `propext`, `Classical.choice` and `Quot.sound`, checks target coverage and emits `.lake/route_deps.tsv`.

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
