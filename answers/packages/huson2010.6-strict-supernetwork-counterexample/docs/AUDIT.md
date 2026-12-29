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

* [verify.py](../checks/verify.py) forms literal graphs and enumerates edge splits by removing the edges. It checks the published slot schedule and searches reachable arrays with integer taxon masks, including pendant moves. It checks distinct internal outcomes, replays the search witnesses and lifts the trace on inflated graph examples with each block size in the range 1–3.
* [orders.py](../checks/orders.py) works with unordered sets of names. It searches internal split replacements, appends a terminal continuation and reports support and crossing pairs. The verification command compares this strategy with the full search on the quartet profile.

## Source archive

Build the paper with `tectonic -C docs/paper.tex` using a populated local TeX cache, or omit `-C` to allow TeX dependencies to download. The PDF is included in the package. The archive has fixed entry timestamps and includes paths relative to the package root.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.zip.sha256
sha256sum -c MANIFEST.sha256
```

To test the archived project independently, unpack it in a fresh directory and run the build, Comparator, package and mathematical checks there. The manifest and archive checks run in the enclosing package.
