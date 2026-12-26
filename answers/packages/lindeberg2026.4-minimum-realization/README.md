# Minimum-vertex realizations of LCA constraints

The [manuscript](docs/paper.pdf) gives an exact reduction from chromatic number to minimum-vertex DAG, network and tree realization. For the encoded graph with $n$ vertices and no isolates, the optimum is $2n+1+\chi(H)$. The decision problem is NP-complete for DAGs and networks even when a height-two tree realizes the input.

An exact search for arbitrary relations enumerates partitions of the supported nonsingleton pairs, then closes the order on the assigned LCA names. The algorithm returns a minimum witness and has parameter dependence on the number of supported nonsingleton pairs.

## Reproduction

Run `python checks/check.py` to compare the search with an independent enumeration of small DAGs and to check the coloring examples. The `minimum(n, relation, network=False)` function in [algorithm/realization.py](algorithm/realization.py) accepts taxon labels from zero to `n-1`. Encode a singleton by repeating its label. A successful return gives the vertex count and the reachability arcs oriented from each ancestor to its strict descendants.

Build the paper with `tectonic -X compile docs/paper.tex`. From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The registered Lean statements verify the finite reachability model, both support bounds, the exact coloring value and budget equivalence, and the fixed-name saturation criterion. The complexity classes and search runtime are manuscript results. [Comparator](lean/palomar/MinimumRealization/comparator.json) · [Archive checksum](submission.sha256)
