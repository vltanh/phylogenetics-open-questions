# Verification

From the package root run the commands below. The mathematical checks require Python 3.10 or later. The metadata schema check also uses PyYAML and jsonschema.

```sh
python -B checks/verify.py
python -B checks/catalogue.py --schema
(cd lean && lake build && lake env lean scripts/Audit.lean)
python -B checks/check_routes.py
python -B checks/comparator.py
tectonic docs/paper.tex
```

[The toolchain](lean/lean-toolchain), [Lake file](lean/lakefile.toml) and [manifest](lean/lake-manifest.json) pin Lean, Mathlib and its dependencies. The [metadata checker](checks/catalogue.py) validates target order, synchronization of the [wrappers](checks/sync_palomar.py) and the [schema](checks/palomar-v0.4.schema.json). The [audit](lean/scripts/Audit.lean) imports proof bodies and runs `collectAxioms` over all library and Solution declarations. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. Only the Challenge contains benchmark proof holes.

[The proof reference check](checks/check_routes.py) compares [numbered TeX proofs](docs/paper.tex) to the recorded [reference list](docs/paper_routes.tsv) and the Lean dependencies in `lean/.lake/route_deps.tsv`. The [Comparator driver](checks/comparator.py) requires `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron` from the pinned toolchain. It exports Challenge and Solution separately, then checks with Lean, NanoDa and verified Con-Ron.

[The executable checks](checks/verify.py) enumerate labelled forests and parent assignments with exact rational probabilities for rational values of $x=e^{-t}$. The transition kernel from $k$ to $j$ lineages uses the pure-death rates $r_i=\binom i2$. For $1\le j\le k$ the probability equals

$$
 \left(\prod_{i=j+1}^k r_i\right)
 \sum_{i=j}^k \frac{x^{r_i}}{\prod_{h=j,\ h\ne i}^k(r_h-r_i)} .
$$

This is the partial-fraction expansion of the holding-time convolution. Empty forests remain empty. Each merger is uniform conditional on the drop in lineage number. The checks compare the exact law to independent path-based and tree-based switch calculations, including endpoint probabilities, zero durations and multiple arrivals at a reticulation. Dyadic decay examples test the precision thresholds at durations scaled by $\log 2$. The Lean calendar theorem concerns the actual unscaled integer durations.

The checks cover a unary root above a single tip and a unary stem above a star. They evaluate binomial tails, rational rejection weights and deterministic factor inequalities. Seeded simulations compare the rational sampler to a finite-state reference using rational approximations of the exponentials. These comparisons include a star tree, a binary zero-duration refinement, a bit cutoff and an edge with a large binary duration. They are regression tests. The probability guarantees come from the [mathematical argument](docs/paper.pdf), with formal scope recorded in the [proof map](docs/FORMALIZATION.md).

Run `python3 -B checks/build_archive.py --check` and `sha256sum -c palomar-source.zip.sha256` in the catalogue to compare the archive with the manuscript, executable checks and proof sources. Reproduce the archive with `python3 -B checks/build_archive.py`.
