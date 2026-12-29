# Minimizing hybrid vertices under least common ancestor constraints

For [lindeberg2026.5](../../../questions/lindeberg2026.5.json), the budget problem is NP-complete for both the total number of hybrid vertices and their maximum number in a block. The result holds for DAGs and single-rooted networks, with or without additional incomparability data. Hardness already holds at budget three for realizable acyclic comparison relations. Finding an optimal realization is NP-hard.

The reduction realizes the chromatic number as each optimum. For arbitrary inputs a polynomial bound on witness size preserves both costs. For fully prescribed anchored clusters, a forest order gives an exact polynomial construction for the total minimum. An antichain gives both minima simultaneously. With partial memberships, global conflicts determine the total cost. Only conflicts within a required overlap component matter for the maximum block cost. A single network need not attain both minima.

The [paper](docs/paper.pdf) and its [TeX source](docs/paper.tex) give the arguments. The [proof map](docs/FORMALIZATION.md) relates each numbered result to Lean and explains the scope of the complexity conclusions. The formal proofs follow the paper's dependencies. See the [source audit](RESEARCH_NOTE.md), [verification guide](VERIFICATION.md), [Comparator configuration](lean/palomar/AnchoredHybrids/comparator.json) and [metadata](lean/palomar/AnchoredHybrids/formalization.yaml).

## Run the examples

The Python programs use the standard library. A prescribed forest supplies a `parents` mapping to an immediate parent or `null`, and a `leaf_rows` mapping to the full upward-closed memberships. The output includes the anchor leaves, comparisons and a realizing network. A `null` block optimum means the input has nested rows and the construction only optimizes the total.

```sh
python3 -B code/solve.py examples/intersecting-components.json
python3 -B code/solve.py examples/ancestor-forest.json
```

For a partial antichain, list `rows` and give each data leaf a list of `required` rows and a list of `excluded` rows. The [example](examples/conflicting-objectives.json) has minimum total three and minimum block maximum two. These optima are incompatible. The solver returns a completion, a coloring and a network for the selected objective.

```sh
python3 -B code/solve.py examples/conflicting-objectives.json
python3 -B code/solve.py --per-block examples/conflicting-objectives.json
python3 -B checks/conflicts_test.py
```

A graph supplies distinct string `vertices` and loopless undirected `edges`. The encoding step is polynomial and independent of the coloring. The solver uses exponential search on small graphs. The certificate checker recomputes the LCAs and costs from the arcs.

```sh
python3 -B code/solve.py --encode-only examples/odd-cycle.json
python3 -B code/solve.py examples/odd-cycle.json | python3 -B code/verifier.py - --network --per-block --budget 3
python3 -B checks/verify.py
```

## Check the formal results

```sh
python3 -B checks/sync_palomar.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [standalone source](palomar-source.zip) has a [SHA-256 checksum](palomar-source.sha256).

Anna Lindeberg, Anton Alfonsson, Vincent Moulton, Guillaume E. Scholz and Marc Hellmuth posed the question. The-Anh Vu-Le directed the research.
