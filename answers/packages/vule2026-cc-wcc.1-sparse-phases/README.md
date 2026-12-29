# When connectivity post-processing recovers sparsely linked blocks

The [paper](docs/paper.pdf) studies when a cut separates merged blocks
and when it divides a true sparse community. It gives an observable
choice among retaining a cluster, splitting into connected components
(CC) and recursively taking minimum cuts (WCC). The test controls the
chance of splitting a fixed homogeneous cluster conditional on its
observed edge count. A procedure that infers a cluster on the same
edges can violate the null law. Applying the test to such clusterings
requires further validation.

The [TeX source](docs/paper.tex), [proof map](docs/REPORT.md),
[Lean project](lean/README.md) and [standalone source](cluster-cuts-palomar.zip)
document the model assumptions and formal results. This is an AI-assisted
research draft with an AI self-review.

Run the following in this directory with Python 3 and PyYAML.

```sh
python3 checks/verify.py
python3 checks/decisions.py
python3 checks/package.py
sha256sum -c MANIFEST.sha256
(cd lean && lake build)
python3 checks/comparator.py
```

For the standalone distribution, extract the archive into a fresh
directory, build there with `lake build` and pass that directory to
`checks/comparator.py`. The script uses local exports from the pinned
toolchain and runs the library audit and Comparator.
