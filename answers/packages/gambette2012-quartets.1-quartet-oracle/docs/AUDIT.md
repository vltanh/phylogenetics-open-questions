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

[The replay script](../checks/comparator.py) creates fresh exports for the tracked targets and the primitives of the pinned toolchain. It checks the exports with Lean, verified Con-Ron and NanoDa. Temporary exports live under the build directory.

## Independent graph checks

[The test program](../checks/verify.py) compares [the generator table](../checks/oracle.py) and [the uniform oracle](../checks/uniform.py) with a simple-path search followed by a second reachability test on the remaining vertices. The examples include trees, cycles, cubic cores, chains of two-port blobs, an unused pendant component and ordered query permutations. For the long bridge chain the comparison uses the underlying tree. The [reduction checker](../checks/certificates.py) tests bridge sides, suppression neighborhoods and final subset witnesses. The suite mutates answers, witnesses and bridge data to test rejection.

Small simple graphs, including disconnected ones, test the finite solver and suppression independently. For bridgeless graphs in the graph atlas with eligible ports the program adds leaves and tests each quartet. Randomly inserting chords exercises the cut decomposition. Direct path traversal in the incidence tree checks the prefix counts. Tree navigation is compared with explicit tree paths.

Marked cubic checks include a tetrahedron, a prism, a cube, the complete bipartite graph on parts of size three, the Petersen graph and sums of planar and nonplanar graphs across matching cuts. Assignments through ten junctions on these examples exhaust the admissible edge multiplicities. Larger fixtures use reproducibly sampled assignments. For small cores the tests compare thinness and guardedness by enumerating junction sets. Diamond-chain swaps test the input lower bound.

## Source archive

Build the paper with `tectonic -C docs/paper.tex` using a populated local TeX cache, or omit `-C` to allow TeX dependencies to download. The PDF is included in the package. The archive has fixed entry timestamps and includes paths relative to the package root.

```sh
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.zip.sha256
sha256sum -c MANIFEST.sha256
```

To test the archived project independently, unpack it in a fresh directory and run the build, Comparator, package and mathematical checks there. The manifest and archive checks run in the enclosing package.
