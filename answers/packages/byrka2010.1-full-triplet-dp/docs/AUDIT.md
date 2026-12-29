# Reproducing the checks

Use the project [toolchain](../lean/lean-toolchain), the revisions in [the Lake manifest](../lean/lake-manifest.json) and the dependencies in [requirements.txt](../checks/requirements.txt). Commands below run from the package root.

```sh
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_package.py
python3 -B checks/verify.py
```

The [interface generator](../checks/generate_palomar.py) derives the Challenge and Solution theorem headers from [the export table](../checks/target-map.json). `python3 -B checks/generate_palomar.py --check` compares the tracked interfaces and Comparator configuration to this output. The Challenge imports definition modules and supplies statement placeholders. The Solution imports the proof library. The metadata and export checks reject admissions in the substantive sources and detect missing modules in the declaration audit.

[The Lean audit](../lean/scripts/Audit.lean) follows declaration dependencies in the proof library and Solution. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Its output includes `lean/.lake/route_deps.tsv`. [The route checker](../checks/check_routes.py) compares the numbered references in [the paper](paper.tex) with [the proof edges](paper_routes.tsv) and those Lean dependencies.

[The replay script](../checks/comparator.py) creates fresh exports for the tracked targets and the primitives of the pinned toolchain. It checks the exports with Lean, verified Con-Ron and NanoDa. Temporary exports live under the build directory. No external submission is needed.

## Independent calculations

* [verify.py](../checks/verify.py) enumerates binary cores up to isomorphism, compares literal probe graphs with [the coefficient file](../checks/coefficients.json), checks all choices of marked positions and validates biconnected components. It compares network scores to the general recurrence through size 20, enumerates uncompressed root placements through size 5, and tests the level-one recurrence and side compositions.
* [chain.py](../checks/chain.py) computes the upper envelopes and the deterministic label assignment. The checks compare envelope queries and the optimum with direct integer maximization through size 66. The constant-time display test is compared with switching enumeration through size 20. Small weighted tests include exhaustive comparisons of conditional permutation scores at every labeling step.
* [triplet_dp.py](../checks/triplet_dp.py) uses the catalogue size-vector algorithm and bit masks of descendant leaves in selected trees. This implementation supplies a direct comparison for the chain optimizer.

## Source archive

Build the paper with `tectonic -C docs/paper.tex` using a populated local TeX cache, or omit `-C` to allow TeX dependencies to download. The PDF is included in the package. The archive has fixed entry timestamps and includes paths relative to the package root.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.zip.sha256
sha256sum -c MANIFEST.sha256
```

To test the archived project independently, unpack it in a fresh directory and run the build, Comparator, package and mathematical checks there. The manifest and archive checks run in the enclosing package.
