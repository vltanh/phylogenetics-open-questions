# Verification guide

Run from the package root using Python 3.10 or later. The statistical checks use the standard library. Metadata checks use PyYAML and jsonschema.

## Examples

Run with assertions enabled.

```sh
python3 -B checks/verify.py
python3 -B checks/decisions.py
python3 -B checks/budget.py
python3 -B checks/catalogue.py
```

* [verify.py](../checks/verify.py) enumerates small count tables, compares the interval search to direct rational likelihood ratios, and checks the Bernstein tails on every axis, including both endpoints. It checks the example brackets, subdivision, marginal size on a null grid and the image formulas.
* [decisions.py](../checks/decisions.py) checks sign certificates including a rational polynomial with an irrational maximizing argument, rejects damaged proofs, tests bounded and exact decisions and checks power inequalities on small tables. The exponential evaluations in these last checks use floating point with tolerance. Calibration uses exact rational arithmetic.
* [budget.py](../checks/budget.py) enumerates latent rows within each error budget and compares the likelihood maximum to the balanced search. It checks monotonicity of the tail controls and a change of decision when one resolution may be wrong.
* [catalogue.py](../checks/catalogue.py) validates the statement order, wrappers, declaration map, source labels, configuration and dependency pins.

## R workflow

With MSCquartets 3.3 installed, use `Rscript --vanilla checks/nanuq.R`. For a source replay with base R supporting `tools::sha256sum`, point the same test to the extracted release. This path exercises the resolved matrix interface, including the actual tree, star and distance routines, without the tree parser or graphics. The [test](../checks/nanuq.R) verifies source and data hashes before loading them. It compares baseline calls to screened calls and computes the expected distance change independently.

```sh
mkdir -p "$HOME/.local/state/agent-scratch"
scratch=$(mktemp -d -p "$HOME/.local/state/agent-scratch")
curl -fLsS https://cran.r-project.org/src/contrib/MSCquartets_3.3.tar.gz -o "$scratch/release.tar.gz"
echo "dbc4cfd72358445c9ffe26fc7105bdc3301680cfe066c80a6da06ce903fe3ebc  $scratch/release.tar.gz" | sha256sum -c -
tar -xf "$scratch/release.tar.gz" -C "$scratch"
Rscript --vanilla checks/nanuq.R "$scratch/MSCquartets/R"
```

If CRAN archives the release, the [archive entry](https://cran.r-project.org/src/contrib/Archive/MSCquartets/) uses the same filename.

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

[Challenge](../lean/palomar/ExactCycleTest/Challenge.lean) imports the definitions and contains deliberate proof holes. [Solution](../lean/palomar/ExactCycleTest/Solution.lean) applies the proved library declarations. [Audit.lean](../lean/scripts/Audit.lean) imports every library and Solution module with private declarations visible. It calls `collectAxioms` on each declaration, permits only `propext`, `Classical.choice` and `Quot.sound`, checks target coverage and emits `.lake/route_deps.tsv`.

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
