# Realizing restricted LCA comparisons

The [catalogue question](../../../questions/ebert2026-constraints.2.json) asks how required and forbidden least common ancestor comparisons constrain a phylogenetic network. For multifurcating rooted trees a least stable root partition gives a polynomial algorithm. For normal networks, level-one networks and galled trees, the paper gives cluster criteria, an exact search and closure tests. In each of those network classes, realization is NP-complete and testing a forced comparison is coNP-complete even on promised feasible inputs.

* [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
* [Definitions and prior work](docs/RESEARCH.md), [proof correspondence](docs/FORMALIZATION.md) and [Lean project](lean/README.md)
* [Rooted tree solver](src/restricted_realization.py), [network solver](src/networks.py) and [network reductions](src/encoding.py)
* [Verification artifacts](SUBMISSION.md)

## Construction and closure

Use Python 3.10 or later with the standard library.

```sh
python3 -B src/restricted_realization.py checks/example.json
python3 -B src/networks.py normal checks/undefined.json
python3 -B src/networks.py level1 checks/third-side.json
python3 -B src/networks.py galled checks/third-side.json
python3 -B src/networks.py vertex-galled checks/example.json
```

The JSON field `taxa` specifies labels from zero through `taxa-1`. A row in `required` or `forbidden` gives two pairs, each encoded by two labels. A repeated label represents a singleton. Required arcs within a strongly connected component impose equality and other arcs impose strict descent of the first LCA from the second. Use `--only-strict-required` for strict descent on each required arc. The field `forbidden_mode` accepts `strict`, `weak` and `strict-lca`. The first two exclude strict or weak descent when both LCAs exist. The last requires both and excludes strict descent. A witness lists children of every vertex, with negative indices for internal vertices.

The network solver searches representatives on the labels in the rows and query. In a normal network it also keeps up to two spare labels for each supported nonsingleton pair. The search is exponential in the size of the pair support. The [undefined-pair example](checks/undefined.json) has a normal realization in ordinary strict-forbidden mode but none in the existence mode. The [third-side example](checks/third-side.json) needs a level-one hybrid of in-degree greater than two and has no galled realization. The `galled` convention admits cycles sharing cut vertices. The `vertex-galled` convention requires disjoint cycle vertices.

In each solver, `forced` checks a comparison on realizable inputs. Use `weak=False` for a strict query. For networks `conditional=True` disregards witnesses where either queried pair has no unique LCA. The default demands existence in every witness. The reduction code constructs the gate rows and explicit assignment witnesses. It supports both the ordinary required convention and a version using only strict required rows with strict prohibitions.

The [normal witness constructor](src/normal_profile.py) converts a rooted DAG into a normal realization on the same leaf set when enough labels are spare. Give `normalize(graph, pairs)` a dictionary of outgoing adjacency lists with leaves numbered from zero, and the pairs to preserve. Each selected internal representative uses an unused label. Failure to find enough labels for this construction leaves feasibility undecided.

## Reproduction

```sh
python3 -B checks/verify.py
python3 -B checks/networks_check.py
python3 -B checks/profiles.py
python3 -B checks/sync_palomar.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
python3 -B ../checks/comparator.py
```

The [tree checks](checks/verify.py) compare recursive construction and forced comparisons with exhaustive small labelled trees. The [network checks](checks/networks_check.py) evaluate reachability and minimal common ancestors directly from arcs, test class membership and compare gate and selector predictions with witness graphs. The [profile tests](checks/profiles.py) compare the reduced search with full enumeration and the normal construction with direct DAG reachability. Complexity classifications and source interpretations are manuscript arguments. The proof map records the mathematical statements covered by Lean.
